import Langlands.Representation.RealReductive.RhoCoverCayleyWall

/-! # The central character determined by an alternating Cartan expansion -/
noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.LinearLieGroup
open RealReductiveGroup

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (hI : R.IsInnerType)
  (ht : R.IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ}
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => R.cartanWeylGroup 𝔱
local notation "χ(" ν ")" => R.cartanSliceParameterCharacter (And.left ht) (R.cartanSliceForm 𝔱 ν)

/-- The complexified rates of the full Weyl expansion for a compact Cartan. -/
def RealReductiveGroup.coverWeylForm (lam : 𝔱 →ₗ[ℝ] ℂ) (w : W) : H →ₗ[ℂ] ℂ :=
  R.cartanSliceForm 𝔱 (R.sliceWeylRate hI ht.isThetaStableCartan lam w)

set_option maxHeartbeats 1300000 in
theorem RealReductiveGroup.coverWeylForm_character (hr : R.IsRegularParameter 𝔱 lam) (w : W) :
    R.cartanSliceParameterCharacter ht.1 (coverWeylForm hI ht lam w) = χ(lam) := by
  have hΔ := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 lam hr
  rw [coverWeylForm, R.cartanSliceParameterCharacter_compact ht hΔ,
    R.cartanSliceParameterCharacter_compact ht hΔ]
  have hn := conjSubalgebra_eq_of_mem_normalizer hI ht.isThetaStableCartan w.out.property
  have he : R.sliceWeylRate hI ht.isThetaStableCartan lam w = R.cartanConjForms hn lam := by
    ext x
    rw [R.cartanConjForms_apply]
    exact congrArg lam (Subtype.ext (R.coe_cartanConjLieEquiv_symm hn x).symm)
  rw [he, R.compactCartanCentralCharacter_cartanConjForms hI ht hΔ hn lam]

variable {X : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X)
  (hX : IsRealRegular (R.cartanSliceSubalgebra 𝔱) X) (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
  (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
  [Fintype (R.cartanWeylGroup 𝔱)]
local notation "P" => R.cartanSlicePositiveRoots B

include hI C hR hX in
set_option maxHeartbeats 3200000 in
theorem FullSliceCharacterTest.rightEvaluation_of_weylAlternatingExpansion
    (hr : R.IsRegularParameter 𝔱 lam) {Θ : R.zeroGroup → ℂ}
    {η : R.rhoCover 𝔱 P →* ℂˣ} {a : ℂ} (hη : R.IsRhoCoverDifferential 𝔱 P η lam)
    (hf : R.IsWeylAlternatingExpansion 𝔱 P Θ η a) (b : R.cartanSubgroup 𝔱)
    (hb : R.IsRegular (b : G)) (t : FullSliceCharacterTest h₀ Θ (b : G))
    (hclass : IsConjugationInvariantNear (t.test : G → ℂ) (b : G)) (z : R.envelopingCenter) :
    rightEnvelopingEvaluation (b : G) t.test (R.expChartEnvelopingEquiv z.val) =
      χ(lam) z * Θ b.val := by
  obtain ⟨q,hq⟩ := R.rhoCoverProjection_surjective 𝔱 P b
  change q.val.1 = b at hq
  let ν := coverWeylForm hI ht lam
  let c := R.sliceWeylCoefficient B hI ht.isThetaStableCartan η a q
  have htend : Tendsto (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) (𝓝 0) (𝓝 (b : G)) := by
    have hc : Continuous (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) :=
      continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
    simpa only [R.cartanSlice_zero, mul_one] using hc.tendsto 0
  have hnum : R.HasCartanSliceNumerator B (C.rho X) (b : G) (t.test : G → ℂ) ν c := by
    filter_upwards [htend.eventually (t.neighborhood.isOpen.mem_nhds t.mem_neighborhood)] with y hy
    have hreg : R.IsRegular ((q.val.1 : G) * R.cartanSlice 𝔱 y) := by
      rw [hq]; exact t.subset_regular hy
    have h := R.cartanSliceNumerator_of_weylAlternatingExpansion B hI ht.isThetaStableCartan C
      hR h₀ hη hf q y hreg
    rw [hq] at h
    rw [t.eqOn hy]
    refine h.trans (Finset.sum_congr rfl fun w _ => ?_)
    congr 2
    exact (R.complexCartanForm_one (R.sliceWeylRate hI ht.isThetaStableCartan lam w) y).symm.trans
      (by change _ = R.cartanSliceForm 𝔱 _ (R.cartanSliceEquiv 𝔱 (1 ⊗ₜ[ℝ] y))
          rw [R.complexCartanForm_one, R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul])
  have hfix := R.mem_cartanSubgroup.mp b.property
  have hg := R.geometricExpansion_of_cartanSliceNumerator B ht.1 hb hfix hnum
  have he := R.rightEnvelopingEvaluation_mul_cartanSliceDenominator ht.1 hX B (b : G) hb hfix
    t.test hclass (fun w => ν w - C.rho X) c hg z
  have hscalar (w : W) : highestWeightVermaCentralCharacter
      (R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht.1) hX (ν w - C.rho X)
      (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z) = χ(lam) z := by
    rw [← expChartCentralCharacter_parameter 𝔱 ht.1 hX C (ν w)]
    rw [show R.cartanSliceParameterCharacter ht.1 (ν w) = χ(lam) from
      coverWeylForm_character hI ht hr w]
    exact congrArg χ(lam) ((LieEnvelopingEquiv.center R.expChartEnvelopingEquiv).symm_apply_apply z)
  have hzero := hnum.self_of_nhds
  simp only [map_zero, Complex.exp_zero, one_mul, R.cartanSlice_zero, mul_one,
    t.eqOn t.mem_neighborhood, Function.comp_apply] at hzero
  have hv : (R.fullSliceEquiv h₀).symm (b : G) = b.val := (R.fullSliceEquiv h₀).symm_apply_apply b.val
  rw [hv] at hzero
  simp only [hscalar, ← Finset.mul_sum] at he
  have ha := R.realWeight_zero_of_cartanSliceAdjointEigenvalue_eq_one ht.1 hb hfix B
  apply mul_right_cancel₀ (show (∏ i : B.NegativeLetterIndex,
    (1 - R.cartanSliceAdjointEigenvalue B (b : G) i)) ≠ 0 from
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi => (ne_of_lt i.2) (ha i hi.symm))
  rw [he, ← hzero, mul_assoc, mul_comm _ (Θ b.val)]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

include hI C hR hX h₀ in
set_option maxHeartbeats 2600000 in
/-- One nonzero regular Cartan value suffices to identify the infinitesimal
character of the representation from the alternating expansion. -/
theorem RealReductiveGroup.hasSpecifiedInfinitesimalCharacter_of_weylAlternatingExpansion
    (hr : R.IsRegularParameter 𝔱 lam) {Θ : R.zeroGroup → ℂ}
    {η : R.rhoCover 𝔱 P →* ℂˣ} {a : ℂ} (hη : R.IsRhoCoverDifferential 𝔱 P η lam)
    (hf : R.IsWeylAlternatingExpansion 𝔱 P Θ η a) (b : R.cartanSubgroup 𝔱)
    (hb : R.IsRegular (b : G)) (hne : Θ b.val ≠ 0)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G}
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) (hΘ : IsRegularCharacterFunction π 1 μ Θ) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ(lam) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hscalar := ((irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm).2 _ _ hHC).1 hI
  obtain ⟨ψ,hψ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hscalar
  obtain ⟨t⟩ := exists_fullSliceCharacterTest h₀ hs hI hirr hunit hΘ hb
  have hclass := t.isConjugationInvariantNear (hs := hs) hΘ
  have he : ψ = χ(lam) := by
    ext z
    apply mul_right_cancel₀ hne
    have h := t.rightEvaluation_of_centralAction h₀ hs hI hirr hunit hΘ ψ hψ z
    rw [show (R.fullSliceEquiv h₀).symm (b : G) = b.val from
      (R.fullSliceEquiv h₀).symm_apply_apply b.val] at h
    exact h.symm.trans (t.rightEvaluation_of_weylAlternatingExpansion hI ht B hX C hR h₀
      hr hη hf b hb hclass z)
  exact he ▸ hψ

end Langlands.RealReductive
