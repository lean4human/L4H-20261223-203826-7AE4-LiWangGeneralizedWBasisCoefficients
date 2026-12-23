import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ x y
  unfold LiWangW_column
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold LiWangW_tensorCoeff
  by_cases h : y = LiWangW_flip j x
  · subst h
    simp only [↓reduceIte]
    have hprod :
        (∏ i : Fin n,
          if i = j then
            if LiWangW_flip j x i = !(x i) then (1 : ℂ) else 0
          else if LiWangW_flip j x i = x i then
            if i < j ∧ x i = true then (-1 : ℂ) else 1
          else 0) =
        ∏ i : Fin n, if i < j ∧ x i = true then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [LiWangW_flip]
      · simp [LiWangW_flip, hij]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ LiWangW_flip j x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hij : i = j
    · subst hij
      simp [LiWangW_flip] at hi
      simp [hi]
    · simp [LiWangW_flip, hij] at hi
      simp [hij, hi]
