import Langlands.Covering.KazhdanPatterson.KPFixedCentreInsertion
import Langlands.Representation.Hecke.NormalizedIndicator

/-! # Local Hecke tests inserted at a compact open level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Set HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open scoped Pointwise CompactlySupported RestrictedProduct Classical

section Local
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center G)) [IsFiniteMeasureOnCompacts ν]
  (ω : Subgroup.center G →* ℂˣ) (hω : Continuous ω)
local notation "Z" => Subgroup.center G

/-- The factor on the full centre associated with the normalized level idempotent. -/
def kpFullLevel (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) : G → ℂ :=
  centerAverage ν ω (normalizedIndicator μ J hJ)

include hω in
theorem centerAverage_convolution (a b : SchwartzBruhat G) (g : G) :
    centerAverage ν ω (TestFunction.convolution μ a b) g =
      ∫ x, a x * centerAverage ν ω b (x⁻¹ * g) ∂μ := by
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaFinite ν := by infer_instance
  let I := fun (z : Z) (x : G) => a x * b (x⁻¹ * (z.val * g)) * (ω z : ℂ)
  have hI : Continuous (Function.uncurry I) :=
    ((a.continuous.comp continuous_snd).mul (b.continuous.comp
      (continuous_snd.inv.mul ((continuous_subtype_val.comp continuous_fst).mul_const g)))).mul
      (Units.continuous_val.comp (hω.comp continuous_fst))
  have hs : HasCompactSupport (Function.uncurry I) := by
    have hK := (a.hasCompactSupport.isCompact.mul b.hasCompactSupport.isCompact).mul
      (isCompact_singleton (x := g⁻¹))
    apply HasCompactSupport.of_support_subset_isCompact
      ((hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).prod a.hasCompactSupport.isCompact)
    rintro ⟨z,x⟩ h
    have ha : a x ≠ 0 := fun h0 => h (by simp [I, h0])
    have hb : b (x⁻¹ * (z.val * g)) ≠ 0 := fun h0 => h (by simp [I, h0])
    exact ⟨⟨z.val * g, ⟨x, subset_closure ha, _, subset_closure hb, mul_inv_cancel_left _ _⟩,
      g⁻¹, rfl, mul_inv_cancel_right _ _⟩, subset_closure ha⟩
  have he := integral_integral_swap (μ := ν) (ν := μ) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold I
    rw [integral_mul_const]
    rfl
  · apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [centerAverage, ← integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold I
    rw [← mul_assoc x⁻¹, Subgroup.mem_center_iff.mp z.property x⁻¹, mul_assoc, mul_assoc]

include hω in
theorem kpFullLevel_replace (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))
    (a : SchwartzBruhat G) (ha : ∀ k : J, ∀ x, a (x * (k : G)) = a x) (g : G) :
    centerAverage ν ω a g = ∫ x, a x * kpFullLevel μ ν ω J hJ (x⁻¹ * g) ∂μ := by
  have he : TestFunction.convolution μ a (normalizedIndicator μ J hJ) = a :=
    mul_normalizedIndicator_of_rightInvariant μ J hJ a ha
  simpa only [he, kpFullLevel] using centerAverage_convolution μ ν ω hω a (normalizedIndicator μ J hJ) g
end Local

section Global
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t s : KPTraceCentralTest Γ} {f f' : ∀ i, G i → ℂ}
  (hp : Continuous p) (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)]
  [LocallyCompactSpace (G i)] [SecondCountableTopology (G i)]
  [MeasurableSpace (G i)] [BorelSpace (G i)]
  (μ : Measure (G i)) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center (G i)))
  [IsFiniteMeasureOnCompacts ν] (ω : Subgroup.center (G i) →* ℂˣ) (hω : Continuous ω)

include hω in
/-- Replace a level factor by the full average of any test invariant on the right at that level. -/
theorem HasKPTestProduct.level_action (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))
    (a : SchwartzBruhat (G i)) (ha : ∀ k : J, ∀ x, a (x * (k : G i)) = a x)
    (hoff : ∀ k, k ≠ i → f' k = f k) (h0 : f i = kpFullLevel μ ν ω J hJ)
    (h1 : f' i = centerAverage ν ω a)
    (hsur : Function.Surjective p) (ht : HasKPTestProduct p t.full f)
    (hs : HasKPTestProduct p s.full f') (hΩ : t.ω = s.ω) (hm : t.μ = s.μ)
    [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : H →* (E →L[ℂ] E)) (hc : ∀ y, Continuous fun g => R g y)
    (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (y : E) :
    (∫ g, s.cut g • R g y ∂dg) = ∫ x, a x • R (kpTestInsertion hp i x)
      (∫ g, t.cut g • R g y ∂dg) ∂μ := by
  let b : C_c(G i, ℂ) := ⟨⟨a, a.continuous⟩, a.hasCompactSupport⟩
  refine ht.action hp i μ b hoff ?_ hsur hs hΩ hm R hc hΓ dg y
  intro g
  rw [h0, h1]
  exact kpFullLevel_replace μ ν ω hω J hJ a ha g
end Global

end Langlands.KazhdanPatterson
