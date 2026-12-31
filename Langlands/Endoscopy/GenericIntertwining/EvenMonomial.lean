import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalParameter

/-! # A monomial isometry of determinant one makes evenly many inversions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm
open scoped _root_.Matrix

variable {n : ℕ}

private theorem same_row_of_weight {i j : Fin n}
    (h : ∀ t : Fin n → ℂˣ, t i = t j) : i = j := by
  by_contra hne
  let z := Units.mk0 (2 : ℂ) two_ne_zero
  have he := congrArg Units.val (h (fun k => if k = i then z else 1))
  norm_num [Ne.symm hne, z] at he

private theorem not_rev_weight (i j : Fin n)
    (h : ∀ t : Fin n → ℂˣ, t i = (t j)⁻¹) : False := by
  let z := Units.mk0 (2 : ℂ) two_ne_zero
  have he : (z : ℂ) * (z : ℂ) = 1 := congrArg Units.val (show z * z = 1 by
    conv_lhs => lhs; rw [show z = z⁻¹ from h (fun _ => z)]
    exact inv_mul_cancel z)
  norm_num [z] at he

theorem eq_of_weight_sp {x y : Index .sp n}
    (h : ∀ t : Fin n → ℂˣ, weight .sp x t = weight .sp y t) : x = y := by
  rcases coord_cases .sp x with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨hx,hx'⟩
  · rcases coord_cases .sp y with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨hy,hy'⟩
    · simp only [weight_row_eq] at h
      rw [same_row_of_weight h]
    · simp only [weight_row_eq, weight_rev_row] at h
      exact (not_rev_weight i j h).elim
    · exact (sp_not_middle _ hy hy').elim
  · rcases coord_cases .sp y with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨hy,hy'⟩
    · simp only [weight_row_eq, weight_rev_row] at h
      exact (not_rev_weight j i fun t => (h t).symm).elim
    · simp only [weight_rev_row, inv_inj] at h
      rw [same_row_of_weight h]
    · exact (sp_not_middle _ hy hy').elim
  · exact (sp_not_middle _ hx hx').elim

private theorem signed_of_rev (p : Equiv.Perm (Index .sp n))
    (hr : ∀ x, p x.rev = (p x).rev) :
    ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), p = signedPerm .sp σ ε := by
  let f (i : Fin n) := (toPair (p (row .sp i))).1
  let ε (i : Fin n) := (toPair (p (row .sp i))).2
  have hh (i : Fin n) : p (row .sp i) = if ε i then (row .sp (f i)).rev else row .sp (f i) :=
    ((pairCoord n).symm_apply_apply (p (row .sp i))).symm
  have same {i j : Fin n} (h : p (row .sp i) = p (row .sp j)) : i = j :=
    Fin.ext (congrArg (fun x : Index .sp n => x.val) (p.injective h))
  have opp {i j : Fin n} (h : p (row .sp i) = (p (row .sp j)).rev) : False := by
    rw [← hr] at h
    exact rev_row_not_lt .sp j (by rw [← p.injective h]; exact i.isLt)
  have hinj : Function.Injective f := by
    intro i j hij
    cases ei : ε i <;> cases ej : ε j
    · apply same; simp [hh i, hh j, ei, ej, hij]
    · exact (opp (i := i) (j := j) (by simp [hh i, hh j, ei, ej, hij])).elim
    · exact (opp (i := i) (j := j) (by simp [hh i, hh j, ei, ej, hij])).elim
    · apply same; simp [hh i, hh j, ei, ej, hij]
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have he (i : Fin n) : p (row .sp i) = signedPerm .sp σ ε (row .sp i) := by
    rw [signedPerm_apply, revExtend_row]
    exact hh i
  refine ⟨σ,ε,Equiv.ext fun x => ?_⟩
  rcases coord_cases .sp x with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨hx,hx'⟩
  · exact he i
  · rw [hr, he, signedPerm_rev]
  · exact (sp_not_middle _ hx hx').elim

variable (m : ℕ)

set_option quotPrecheck false
local notation "I" => Index .sp (m + 1)
local notation "M" => Mat .sp (m + 1) ℂ

private theorem isometry_column_pair (A : M) (p : Equiv.Perm I)
    (hs : ∀ i j, j ≠ p i → A j i = 0) (hJ : Aᵀ * evenForm m * A = evenForm m) (i : I) :
    p i.rev = (p i).rev ∧ A (p i) i * A (p i.rev) i.rev = 1 := by
  have he := congrArg (fun B : M => B i i.rev) hJ
  change (Aᵀ * evenForm m * A) i i.rev = evenForm m i i.rev at he
  rw [Matrix.mul_apply, Finset.sum_eq_single (p i.rev) (fun j _ hj => by rw [hs _ _ hj, mul_zero])
    (by simp), Matrix.mul_apply, Finset.sum_eq_single (p i) (fun j _ hj => by
      rw [Matrix.transpose_apply, hs _ _ hj, zero_mul]) (by simp), Matrix.transpose_apply] at he
  simp only [evenForm, Matrix.of_apply, ↓reduceIte] at he
  split_ifs at he with h
  · exact ⟨h, by simpa using he⟩
  · simp at he

private theorem det_eq_sign (A : M) (p : Equiv.Perm I)
    (hs : ∀ i j, j ≠ p i → A j i = 0) (hJ : Aᵀ * evenForm m * A = evenForm m) :
    A.det = Equiv.Perm.sign p • (1 : ℂ) := by
  have hp : ∏ i, A (p i) i = 1 := by
    refine Finset.prod_involution (fun x _ => x.rev) (fun x _ =>
      (isometry_column_pair m A p hs hJ x).2) (fun x _ _ => ?_)
      (fun x _ => Finset.mem_univ _) (fun x _ => Fin.rev_rev x)
    intro hx
    have h1 := Fin.val_rev x
    have h2 : size .sp (m + 1) = 2 * (m + 1) := rfl
    have h3 := congrArg Fin.val hx
    have h4 := x.isLt
    omega
  rw [Matrix.det_apply, Finset.sum_eq_single p, hp]
  · intro q _ hq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (q : I → I) ≠ p from fun h => hq (Equiv.ext (congrFun h)))
    rw [Finset.prod_eq_zero (f := fun j => A (q j) j) (Finset.mem_univ i) (hs i (q i) hi), smul_zero]
  · simp

/-- A matrix preserving the split form whose rows have at most one nonzero entry and
whose determinant is one realizes an even signed permutation. -/
theorem even_signed_support (A : M) (hJ : Aᵀ * evenForm m * A = evenForm m) (hd : A.det = 1)
    (hu : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) :
    ∃ (σ : Equiv.Perm (Fin (m+1))) (ε : Fin (m+1) → Bool),
      Even (Finset.univ.filter fun i => ε i = true).card ∧
      ∀ i, A (signedPerm .sp σ ε i) i ≠ 0 := by
  have hn : A.det ≠ 0 := hd ▸ one_ne_zero
  rw [Matrix.det_apply] at hn
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hpn (i : I) : A (p i) i ≠ 0 := fun hi => hp (by
    rw [Finset.prod_eq_zero (f := fun j => A (p j) j) (Finset.mem_univ i) hi, smul_zero])
  have hs (i j : I) (hne : j ≠ p i) : A j i = 0 := by
    by_contra h
    obtain ⟨k,rfl⟩ := p.surjective j
    exact hne (congrArg p (hu _ _ _ (hpn k) h))
  obtain ⟨σ,ε,rfl⟩ := signed_of_rev p (fun x => (isometry_column_pair m A p hs hJ x).1)
  refine ⟨σ, ε, ?_, hpn⟩
  rw [det_eq_sign m A _ hs hJ, sign_signedPerm_sp] at hd
  by_contra he
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hd
  norm_num at hd

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
