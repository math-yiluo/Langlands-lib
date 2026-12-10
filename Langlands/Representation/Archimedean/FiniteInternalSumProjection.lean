import Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Bounded projections for a finite internal sum -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

section InternalSum

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (C : ι → Submodule ℂ V)

private def sumInclusions : (∀ i, C i) →L[ℂ] V :=
  ∑ i, (C i).subtypeL.comp (ContinuousLinearMap.proj i)

omit [DecidableEq ι] [CompleteSpace V] in
private theorem sumInclusions_apply (x : ∀ i, C i) :
    sumInclusions C x = ∑ i, (x i : V) := by
  simp [sumInclusions]

omit [CompleteSpace V] in
private theorem sum_coe_single (i : ι) (x : C i) :
    (∑ j, ((Pi.single i x : ∀ i, C i) j : V)) = x := by
  rw [Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Submodule.coe_zero]
  · simp

omit [CompleteSpace V] in
private theorem sumInclusions_comp :
    (sumInclusions C).toLinearMap.comp
      (DirectSum.linearEquivFunOnFintype ℂ ι (fun i => C i)).toLinearMap =
      DirectSum.coeLinearMap C := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change sumInclusions C (DirectSum.linearEquivFunOnFintype ℂ ι (fun i => C i)
    (DirectSum.lof ℂ ι (fun i => C i) i x)) =
    DirectSum.coeLinearMap C (DirectSum.lof ℂ ι (fun i => C i) i x)
  rw [DirectSum.linearEquivFunOnFintype_lof, DirectSum.coeLinearMap_lof, sumInclusions_apply]
  exact sum_coe_single C i x

/-- The sum of the inclusions of finitely many closed internal summands is a continuous linear
isomorphism. -/
def internalSumEquiv (hclosed : ∀ i, IsClosed (C i : Set V)) (hC : DirectSum.IsInternal C) :
    (∀ i, C i) ≃L[ℂ] V := by
  letI (i : ι) : CompleteSpace (C i) := (hclosed i).completeSpace_coe
  let e := DirectSum.linearEquivFunOnFintype ℂ ι (fun i => C i)
  let F := (LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hC)
  have hF : ⇑(sumInclusions C) = ⇑(e.symm.trans F) := by
    funext x
    have h := LinearMap.congr_fun (sumInclusions_comp C) (e.symm x)
    change sumInclusions C (e (e.symm x)) = F (e.symm x) at h
    rw [e.apply_symm_apply] at h
    exact h
  exact (e.symm.trans F).toContinuousLinearEquivOfContinuous (hF ▸ (sumInclusions C).continuous)

theorem internalSumEquiv_apply (hclosed : ∀ i, IsClosed (C i : Set V))
    (hC : DirectSum.IsInternal C) (x : ∀ i, C i) :
    internalSumEquiv C hclosed hC x = ∑ i, (x i : V) := by
  let e := DirectSum.linearEquivFunOnFintype ℂ ι (fun i => C i)
  have h := LinearMap.congr_fun (sumInclusions_comp C) (e.symm x)
  change sumInclusions C (e (e.symm x)) = internalSumEquiv C hclosed hC x at h
  rw [e.apply_symm_apply, sumInclusions_apply] at h
  exact h.symm

/-- The bounded coordinate projection to an internal summand. -/
def internalSumProjection (hclosed : ∀ i, IsClosed (C i : Set V)) (hC : DirectSum.IsInternal C)
    (i : ι) : V →L[ℂ] C i :=
  (ContinuousLinearMap.proj i).comp (internalSumEquiv C hclosed hC).symm.toContinuousLinearMap

variable (hclosed : ∀ i, IsClosed (C i : Set V)) (hC : DirectSum.IsInternal C)

@[simp] theorem internalSumProjection_coe (i : ι) (x : C i) :
    internalSumProjection C hclosed hC i x = x := by
  let e := internalSumEquiv C hclosed hC
  have hx : e (Pi.single i x) = x := by
    rw [internalSumEquiv_apply]
    exact sum_coe_single C i x
  change e.symm (x : V) i = x
  rw [← hx, e.symm_apply_apply, Pi.single_eq_same]

theorem sum_internalSumProjection (x : V) :
    (∑ i, ((internalSumProjection C hclosed hC i x : C i) : V)) = x := by
  let e := internalSumEquiv C hclosed hC
  calc
    _ = e (e.symm x) := (internalSumEquiv_apply C hclosed hC _).symm
    _ = _ := e.apply_symm_apply x

variable {G : Type*} [Group G] (ρ : G →* (V →L[ℂ] V)) (H : Subgroup G)
  (hstable : ∀ i g, g ∈ H → ∀ x ∈ C i, ρ g x ∈ C i)

include hstable in
/-- The coordinate projection followed by the inclusion commutes with the subgroup action
when each summand is invariant. -/
theorem internalSumProjection_commute (i : ι) (g : G) (hg : g ∈ H) :
    Commute ((C i).subtypeL.comp (internalSumProjection C hclosed hC i)) (ρ g) := by
  let e := internalSumEquiv C hclosed hC
  let p := internalSumProjection C hclosed hC
  change ((C i).subtypeL.comp (p i)) * ρ g = ρ g * ((C i).subtypeL.comp (p i))
  ext x
  let y (j : ι) : C j := ⟨ρ g (p j x), hstable j g hg (p j x) (p j x).2⟩
  have he : e y = ρ g x := by
    rw [internalSumEquiv_apply, ← sum_internalSumProjection C hclosed hC x, map_sum]
  change (e.symm (ρ g x) i : V) = ρ g (p i x)
  rw [← he, e.symm_apply_apply]

end InternalSum

section FiniteIndex

variable {ι G V : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
  (ρ : G →* (V →L[ℂ] V)) (H : Subgroup G) [Finite (G ⧸ H)]
  (C : ι → Submodule ℂ V) (hclosed : ∀ i, IsClosed (C i : Set V))
  (hC : DirectSum.IsInternal C) (hstable : ∀ i g, g ∈ H → ∀ x ∈ C i, ρ g x ∈ C i)

/-- In the scalar commutant case, at least one coordinate projection has a nonzero scalar
sum of conjugates over the component cosets. -/
theorem exists_nonzero_smul_of_internalSum
    (hscalar : ∀ T : V →L[ℂ] V, (∀ g, Commute T (ρ g)) →
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ V) :
    ∃ (i : ι) (c : ℂ), c ≠ 0 ∧
      finiteIndexConjugateSum ρ H ((C i).subtypeL.comp (internalSumProjection C hclosed hC i))
        (internalSumProjection_commute C hclosed hC ρ H hstable i) =
        c • ContinuousLinearMap.id ℂ V := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let p (i : ι) := (C i).subtypeL.comp (internalSumProjection C hclosed hC i)
  let hp (i : ι) := internalSumProjection_commute C hclosed hC ρ H hstable i
  let B (i : ι) := finiteIndexConjugateSum ρ H (p i) (hp i)
  have hpSum : (∑ i, p i) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [p] using sum_internalSumProjection C hclosed hC x
  have hBsum : (∑ i, B i) = (Fintype.card (G ⧸ H) : ℕ) • (1 : V →L[ℂ] V) := calc
    _ = ∑ i, ∑ q : G ⧸ H, ρ q.out * p i * ρ q.out⁻¹ := by
      simp only [B, finiteIndexConjugateSum, finsum_eq_sum_of_fintype, quotientConjugate_out]
    _ = ∑ q : G ⧸ H, ρ q.out * (∑ i, p i) * ρ q.out⁻¹ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      simp only [hpSum, mul_one, ← map_mul, mul_inv_cancel, map_one, Finset.sum_const,
        Finset.card_univ]
  have hn : ∃ i, B i ≠ 0 := by
    by_contra! h
    simp only [h, Finset.sum_const_zero, ← Nat.cast_smul_eq_nsmul ℂ] at hBsum
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have he := DFunLike.congr_fun hBsum x
    have hcard : (Fintype.card (G ⧸ H) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (smul_ne_zero hcard hx) (by simpa using he.symm)
  obtain ⟨i, hi⟩ := hn
  obtain ⟨c, hc⟩ := hscalar (B i) (finiteIndexConjugateSum_commute ρ H (p i) (hp i))
  exact ⟨i, c, fun hz => hi (hc.trans (hz ▸ zero_smul _ _)), hc⟩

end FiniteIndex

end Langlands.Archimedean
