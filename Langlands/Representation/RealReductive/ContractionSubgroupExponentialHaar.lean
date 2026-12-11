import Langlands.Geometry.Manifold.ContractingGroupCoordinatesHaar
import Langlands.Representation.RealReductive.IwasawaContraction

/-! # Haar measure in exponential coordinates on a contraction subgroup -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ContDiff Topology
open Langlands.LinearLieGroup Langlands.Geometry.Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  {G : Subgroup Aˣ} (hG : IsClosed (G : Set Aˣ)) {q : Aˣ} (hq : q ∈ G)

local notation "N" => contractionSubgroup G q
local notation "W" => lieSubmodule N (isClosed_contractionSubgroup hG q)

private def contractionExpEquiv : W ≃ N := by
  have h := bijOn_expUnit_contractionSubgroup hG hq
  refine Equiv.ofBijective (fun x : W ↦ ⟨expUnit A x, h.mapsTo x.2⟩) ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val he))
  · intro y
    obtain ⟨x, hx, hxy⟩ := h.surjOn y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

private theorem coe_contractionExpEquiv_apply (x : W) :
    (contractionExpEquiv hG hq x : Aˣ) = expUnit A x := rfl

private theorem coe_contractionExpEquiv_symm_eq {r : N} {x : A}
    (hx : x ∈ W) (he : expUnit A x = (r : Aˣ)) :
    ((contractionExpEquiv hG hq).symm r : A) = x := by
  let e := contractionExpEquiv hG hq
  have hr : e ⟨x, hx⟩ = r := Subtype.ext he
  exact congrArg Subtype.val (e.injective ((e.apply_symm_apply r).trans hr.symm))

/-- The exponential is a global homeomorphism from the Lie submodule to
the contraction subgroup. -/
def contractionSubgroupExpHomeomorph : W ≃ₜ N where
  toEquiv := contractionExpEquiv hG hq
  continuous_toFun := continuous_induced_rng.2 ((continuous_expUnit A).comp continuous_subtype_val)
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.mpr fun r ↦ ?_)
    obtain ⟨U, f, hU, hr, hf, he⟩ := exists_contractionLog_extension hG hq r.2
    let j (p : N) : A := ((p : Aˣ) : A)
    have hj : Continuous j := Units.continuous_val.comp continuous_subtype_val
    have hfAt : ContinuousAt f (j r) := hf.continuousOn.continuousAt (hU.mem_nhds hr)
    have hc : ContinuousAt (f ∘ j) r := hfAt.comp (x := r) hj.continuousAt
    apply hc.congr
    filter_upwards [hj.continuousAt.tendsto (hU.mem_nhds hr)] with p hp
    obtain ⟨hpW, hExp⟩ := he p p.2 hp
    exact (coe_contractionExpEquiv_symm_eq hG hq hpW hExp).symm

@[simp]
theorem coe_contractionSubgroupExpHomeomorph_apply (x : W) :
    (contractionSubgroupExpHomeomorph hG hq x : Aˣ) = expUnit A x :=
  coe_contractionExpEquiv_apply hG hq x

@[simp]
theorem contractionSubgroupExpHomeomorph_zero :
    contractionSubgroupExpHomeomorph hG hq 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp [expUnit]

theorem contDiff_groupProductInContractionSubgroupCoordinates :
    ContDiff ℝ ∞ (groupProductInGlobalCoordinates (contractionSubgroupExpHomeomorph hG hq)) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let P := ((W).projectionOnto Q hQ).toContinuousLinearMap
  have hP (x : W) : P (x : A) = x := (W).projectionOnto_apply_left hQ x
  let e := contractionSubgroupExpHomeomorph hG hq
  let j : W →L[ℝ] A := (W).subtypeL
  let F (z : W × W) := exp (j z.1) * exp (j z.2)
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_exp A).comp (j.contDiff.comp contDiff_fst)).mul
      ((contDiff_exp A).comp (j.contDiff.comp contDiff_snd))
  have hEq (z : W × W) : (((e z.1 * e z.2 : N) : Aˣ) : A) = F z := rfl
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let r : N := e z.1 * e z.2
  obtain ⟨U, f, hU, hr, hf, he⟩ := exists_contractionLog_extension hG hq r.2
  have hz : F z ∈ U := (hEq z) ▸ hr
  have hc : ContDiffAt ℝ ∞ (P ∘ f ∘ F) z := by
    exact P.contDiff.contDiffAt.comp z ((hf.contDiffAt (hU.mem_nhds hz)).comp z hF.contDiffAt)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hF.continuous.continuousAt.tendsto (hU.mem_nhds hz)] with p hp
  let s : N := e p.1 * e p.2
  obtain ⟨hsW, hExp⟩ := he s s.2 ((hEq p).symm ▸ hp)
  have hlog := coe_contractionExpEquiv_symm_eq hG hq hsW hExp
  change e.symm s = P (f (F p))
  rw [← hEq p, ← hlog]
  exact (hP (e.symm s)).symm

open private unitConjugation_mem_lieSubmodule from Langlands.Representation.RealReductive.IwasawaContraction

private def contractionLieConjugation {p : Aˣ} (hp : p ∈ Subgroup.normalizer (N : Set Aˣ)) :
    W ≃L[ℝ] W :=
  let M := ((unitConjugation p).comp (W).subtype).codRestrict W fun x ↦
    unitConjugation_mem_lieSubmodule (isClosed_contractionSubgroup hG q) hp x.2
  let K := ((unitConjugation p⁻¹).comp (W).subtype).codRestrict W fun x ↦
    unitConjugation_mem_lieSubmodule (isClosed_contractionSubgroup hG q) (Subgroup.inv_mem _ hp) x.2
  ({ M with
      invFun := K
      left_inv := fun x ↦ Subtype.ext (unitConjugation_inv_apply p x)
      right_inv := fun x ↦ Subtype.ext (unitConjugation_apply_inv p x) } : W ≃ₗ[ℝ] W).toContinuousLinearEquiv

private theorem contractionExp_contractionLieConjugation {p : Aˣ}
    (hp : p ∈ Subgroup.normalizer (N : Set Aˣ)) (x : W) :
    (contractionSubgroupExpHomeomorph hG hq (contractionLieConjugation hG hp x) : Aˣ) =
      MulAut.conj p (contractionSubgroupExpHomeomorph hG hq x : Aˣ) := by
  simp only [coe_contractionSubgroupExpHomeomorph_apply]
  exact expUnit_unitConjugation p x

/-- The exponential sends additive Haar measure on the Lie submodule to
Haar measure on the contraction subgroup. -/
theorem isHaarMeasure_map_contractionSubgroupExpHomeomorph
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure W) [μ.IsAddHaarMeasure] :
    (μ.map (contractionSubgroupExpHomeomorph hG hq)).IsHaarMeasure := by
  let e := contractionSubgroupExpHomeomorph hG hq
  have hnorm (m : ℕ) : (q ^ m)⁻¹ ∈ Subgroup.normalizer (N : Set Aˣ) :=
    Subgroup.inv_mem _ (mem_normalizer_contractionSubgroup (G.pow_mem hq m)
      ((Commute.refl q).pow_right m))
  let C m := contractionLieConjugation hG (hnorm m)
  have hC (x : W) : Tendsto (fun m ↦ C m x) atTop (𝓝 0) := by
    apply Topology.IsInducing.tendsto_nhds_iff Topology.IsInducing.subtypeVal |>.mpr
    have hW : W ≤ contractionSpace q := by
      rw [lieSubmodule_contractionSubgroup hG q]
      exact inf_le_right
    exact mem_contractionSpace.mp (hW x.2)
  apply isHaarMeasure_map_of_contractingGroupCoordinates e
    (contractionSubgroupExpHomeomorph_zero hG hq)
    ((contDiff_groupProductInContractionSubgroupCoordinates hG hq).of_le (by simp))
    C hC _ μ
  intro m x y
  apply e.injective
  apply Subtype.ext
  change (e (e.symm (e (C m x) * e (C m y))) : Aˣ) =
    (e (C m (e.symm (e x * e y))) : Aˣ)
  rw [e.apply_symm_apply]
  change (e (C m x) : Aˣ) * (e (C m y) : Aˣ) = _
  rw [contractionExp_contractionLieConjugation hG hq (hnorm m),
    contractionExp_contractionLieConjugation hG hq (hnorm m),
    contractionExp_contractionLieConjugation hG hq (hnorm m), e.apply_symm_apply]
  exact (map_mul (MulAut.conj (q ^ m)⁻¹) (e x : Aˣ) (e y : Aˣ)).symm

end Langlands.RealReductive
