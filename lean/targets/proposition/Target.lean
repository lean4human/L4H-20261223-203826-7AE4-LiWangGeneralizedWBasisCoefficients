import Mathlib

abbrev LiWangW_Label (n : ℕ) := Fin n → Bool

def LiWangW_flip {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : LiWangW_Label n :=
  fun i => if i = j then !(x i) else x i

def LiWangW_prefix {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < j ∧ x i = true).card

noncomputable def LiWangW_column {n : ℕ} (x y : LiWangW_Label n) : ℂ :=
  ∑ j : Fin n, if y = LiWangW_flip j x then (-1 : ℂ) ^ LiWangW_prefix j x else 0

noncomputable def LiWangW_tensorCoeff {n : ℕ} (j : Fin n)
    (x y : LiWangW_Label n) : ℂ :=
  ∏ i : Fin n,
    if i = j then
      if y i = !(x i) then 1 else 0
    else if y i = x i then
      if i < j ∧ x i = true then -1 else 1
    else 0

/-- The tensor-Pauli definition gives the signed-bit-flip column formula. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (x y : LiWangW_Label n),
    (∑ j : Fin n, LiWangW_tensorCoeff j x y) = LiWangW_column x y

