import Langlands.Endoscopy.Real.ArthurFinitePlace

/-! # The finite centralizer alternative for auxiliary localizations -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open HarmonicAnalysis Parameter Parameter.GlobalGL ArthurPlace

universe u v w

section

variable {K : Type u} [Field K] [TopologicalSpace K] {N : ℕ} (D : Coordinates K N)

/-- On a two-element orbit the diagonal entry at the first coordinate can be prescribed. -/
private theorem exists_pair_scaling (i : Fin N) (hi : D.mate i ≠ i) (t : ℂ) (ht : t ≠ 0) :
    ∃ g : D.Centralizer, g.val.val i i = t := by
  let f : Fin N → ℂ := fun j => if j = i then t else 1
  have hf (j) : f j ≠ 0 := by
    by_cases h : j = i <;> simp [f, h, ht]
  let d : Fin N → ℂ := fun j => f j / f (D.mate j)
  have hpair (j) : d j * d (D.mate j) = 1 := by
    dsimp only [d]
    rw [D.involution j, div_mul_div_cancel₀ (hf _), div_self (hf _)]
  have hdet : (Matrix.diagonal d).det = 1 := by
    have hprod : (∏ j, f (D.mate j)) = ∏ j, f j :=
      Fintype.prod_bijective _ D.involution.bijective _ _ (fun _ => rfl)
    rw [Matrix.det_diagonal]
    dsimp only [d]
    rw [Finset.prod_div_distrib, hprod, div_self (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j))]
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal d) (hdet ▸ one_ne_zero)
  refine ⟨⟨g, hdet, ?_, ?_, ?_⟩, ?_⟩
  · intro j k hjk
    exact Matrix.diagonal_apply_ne d (fun h => hjk (congrArg D.symplectic h))
  · change (Matrix.diagonal d).transpose * D.gram * Matrix.diagonal d = D.gram
    rw [Matrix.diagonal_transpose]
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]
    by_cases h : D.mate j = k
    · rw [← h, hpair, one_mul]
    · simp [Coordinates.gram, h]
  · intro x
    change Matrix.diagonal d * D.image x = D.image x * Matrix.diagonal d
    unfold Coordinates.image
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)
  · change Matrix.diagonal d i i = t
    simp [d, f, hi]

private theorem residual_of_finite (hfin : Finite D.Centralizer) : D.Residual := by
  have hfixed (i) : D.mate i = i := by
    by_contra hi
    obtain ⟨t, ht⟩ :=
      ((Set.finite_range fun g : D.Centralizer => g.val.val i i).insert 0).exists_notMem
    have ht0 : t ≠ 0 := fun h => ht (Set.mem_insert_iff.mpr (Or.inl h))
    exact ht (Set.mem_insert_iff.mpr (Or.inr (exists_pair_scaling D i hi t ht0)))
  refine ⟨fun i => ⟨hfixed i, ?_⟩, fun i j => D.maximal i j (hfixed i) (hfixed j), ?_⟩
  · cases hs : D.symplectic i with
    | false => rfl
    | true =>
      have hw := D.symmetry i
      rw [hfixed i, hs, ite_eq_left rfl] at hw
      exact False.elim ((D.weight i).ne_zero (neg_eq_self.mp hw.symm))
  · intro i x
    have hx := D.dual i x
    rw [hfixed i] at hx
    rw [pow_two, ← mul_inv_cancel (D.χ i x), ← hx]

end

/-- Repeated global blocks affect the multiplicities but leave membership unchanged. -/
private theorem mem_expand_once {C : CuspidalData.{v}} {φ : FormalSum C.Class} {N : ℕ}
    (L : ArthurPlace.Localization.{u,v,w} C φ N) (χ : Quasicharacter L.K) :
    χ ∈ expand L.entries (localize L.components (once (C := C) φ)) ↔
      χ ∈ expand L.entries (localize L.components φ) := by
  classical
  simp only [expand, localize, once, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_dedup]

/-- A finite centralizer forces the residual orthogonal case in degree two or three. -/
theorem arthurFinitePlace : ArthurFinitePlaceStatement.{u,v,w} := by
  intro bound C φ N L hN hfin
  have hr := residual_of_finite L.coords hfin
  refine ⟨hr, ?_⟩
  have hmem (i) : L.coords.χ i ∈ expand L.entries (localize L.components (once (C := C) φ)) := by
    rw [mem_expand_once L, ← L.full]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hle := bound _ L.coords.χ L.sparse hmem hr.2.1 hr.2.2
  omega

end Langlands.Endoscopy.Real
