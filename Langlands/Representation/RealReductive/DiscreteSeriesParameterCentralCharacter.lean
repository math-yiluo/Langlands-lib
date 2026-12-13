import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.CompactCartanCharacterNonvanishingProof
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.DiscreteSeriesRadialCharacter
import Langlands.Representation.RealReductive.HarishChandraTraceCentralCharacter

/-! # Infinitesimal character of a given discrete series of regular parameter -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false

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

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
local notation "Z" => R.envelopingCenter
local notation "L" => leftRegularTestEnvelopingAction (G := G) I
open Langlands.Algebra Langlands.LinearLieGroup

section Haar
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}
  (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)

local notation "e" => R.fullSliceEquiv h₀
local notation "m" => μ.map e

open private integrable_fullSliceCharacterTest from
  Langlands.Representation.RealReductive.FullSliceLocalCharacterProjection

/-- The full-slice character distribution as a complex linear functional on tests. -/
def fullSliceCharacterPairingLinear (hΘ : IsRegularCharacterFunction π χ μ Θ) : Test →ₗ[ℂ] ℂ where
  toFun := R.fullSliceCharacterPairing h₀ μ Θ
  map_add' f g := by
    change (∫ x, (f.val x + g.val x) * Θ ((e).symm x) ∂m) = _
    simp only [add_mul]
    exact integral_add (integrable_fullSliceCharacterTest h₀ hs hΘ f)
      (integrable_fullSliceCharacterTest h₀ hs hΘ g)
  map_smul' c f := by
    change (∫ x, c * f.val x * Θ ((e).symm x) ∂m) = c * R.fullSliceCharacterPairing h₀ μ Θ f
    simp only [mul_assoc]
    exact integral_const_mul c _

omit [μ.IsHaarMeasure] in
@[simp] theorem fullSliceCharacterPairingLinear_apply (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (f : Test) : fullSliceCharacterPairingLinear h₀ hs hΘ f = R.fullSliceCharacterPairing h₀ μ Θ f :=
  rfl

include hs in
set_option maxHeartbeats 800000 in
/-- The trace identity for a central derivative of a test function on the full slice. -/
theorem fullSliceCharacterPairing_central_derivative
    (hR : R.IsInnerType) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hψ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ψ)
    (z : R.envelopingCenter) (φ : Test) :
    R.fullSliceCharacterPairing h₀ μ Θ (L (R.expChartEnvelopingEquiv z.val) φ) =
      ψ z * R.fullSliceCharacterPairing h₀ μ Θ φ := by
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : (m).IsHaarMeasure := (e).isHaarMeasure_map μ
  let σ : IrreducibleUnitaryHilbertRepresentation.{v, w} G R.maximalCompact :=
    { Space := π.Space
      action := π.action
      continuous_action := π.continuous_action
      unitary := hunit
      irreducible := hirr
      admissible := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit }
  have htrace (f : Test) : IsTraceClass (σ.integratedAction I m f) ∧
      operatorTrace (σ.integratedAction I m f) = R.fullSliceCharacterPairing h₀ μ Θ f := by
    have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr f.property
    obtain ⟨T, hT, htr, hI⟩ := hΘ.2.2 f.val hf
    have heq : σ.integratedAction I m f = T := by
      apply ContinuousLinearMap.ext
      intro x
      rw [σ.integratedAction_apply I m f x, (hI x).2]
      exact ((e).toHomeomorph.measurableEmbedding.integral_map
        (μ := μ) (fun g => f.val g • π.action g x))
    have hmap := (e).toHomeomorph.measurableEmbedding.integral_map
      (μ := μ) (fun g => f.val g * Θ ((e).symm g))
    change R.fullSliceCharacterPairing h₀ μ Θ f =
      ∫ g : R.zeroGroup, f.val ((e) g) * Θ ((e).symm ((e) g)) ∂μ at hmap
    rw [heq, htr]
    exact ⟨hT, hmap.symm⟩
  let htc (f : Test) := (htrace f).1
  let T := fullSliceCharacterPairingLinear h₀ hs hΘ
  have hop (f : Test) : σ.integratedAction I m f =
      integratedManifoldTestAction I π.action π.continuous_action m f := by
    ext v
    rw [IrreducibleUnitaryHilbertRepresentation.integratedAction_apply,
      integratedManifoldTestAction_apply]
  have hcentral := R.hasDistributionCentralCharacter_of_trace π hR hirr hunit σ.admissible ψ hψ m T
    (fun f => ⟨hop f ▸ htc f, (htrace f).2.symm.trans (congrArg operatorTrace (hop f))⟩)
  let z' := LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z
  have he : R.expChartCentralCharacter ψ z' = ψ z := by
    exact congrArg ψ ((LieEnvelopingEquiv.center R.expChartEnvelopingEquiv).symm_apply_apply z)
  rw [← he]
  exact hcentral z' φ

include hs in
/-- The local right central derivative of the regular character has the scalar
of the canonical Harish-Chandra module. -/
theorem FullSliceCharacterTest.rightEvaluation_of_centralAction
    {b : G} (q : FullSliceCharacterTest h₀ Θ b)
    (hR : R.IsInnerType) (hirr : π.IsIrreducible) (hunit : π.IsUnitary)
    (hΘ : IsRegularCharacterFunction π χ μ Θ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hψ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ψ)
    (z : R.envelopingCenter) :
    rightEnvelopingEvaluation b q.test (R.expChartEnvelopingEquiv z.val) =
      ψ z * Θ ((e).symm b) := by
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G := R.secondCountableTopology
  let : (m).IsHaarMeasure := (e).isHaarMeasure_map μ
  let z' := R.expChartEnvelopingEquiv z.val
  have hz' (a) : Commute z' a := by
    obtain ⟨c, rfl⟩ := R.expChartEnvelopingEquiv.surjective a
    have hzc : Commute z.val c := (Subalgebra.mem_center_iff.mp z.property c).symm
    exact hzc.map R.expChartEnvelopingEquiv
  let Ψ (g : G) := ψ z * Θ ((e).symm g)
  have hc : ContinuousOn Ψ q.neighborhood := continuousOn_const.mul
    ((hΘ.1.comp (e).symm.continuous.continuousOn (fun _ hx => hx)).mono q.subset_regular)
  apply eqOn_rightRegularTestEnvelopingAction_of_local_pairing m
    (R.isMulRightInvariant_of_isHaarMeasure m) (R.hasInnerComplexAdjoint hR)
    q.neighborhood.isOpen q.test hc z' hz' _ q.mem_neighborhood
  intro φ hφ
  have hm (g : G) : φ.val g * Ψ g = ψ z * (φ.val g * Θ ((e).symm g)) := mul_left_comm _ _ _
  simp only [hm]
  refine ⟨(integrable_fullSliceCharacterTest h₀ hs hΘ φ).const_mul _, ?_⟩
  rw [integral_test_eq_of_eqOn m q.eqOn (L z' φ)
    ((tsupport_leftRegularTestEnvelopingAction_subset I z' φ).trans hφ), integral_const_mul]
  exact fullSliceCharacterPairing_central_derivative h₀ hs hR hirr hunit hΘ ψ hψ z φ

end Haar

/-- For a connected group, the character formula of a given discrete series
identifies the central action on its canonical Harish-Chandra module. -/
theorem RealReductiveGroup.hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter
    [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    {lam : 𝔱 →ₗ[ℝ] ℂ} (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}
    {π : HilbertRepresentation.{v, w} G} (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    (hpos : R.positiveRootsOfForm 𝔱 lam = Δ) :
    HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet)
      (R.compactCartanCentralCharacter h𝔱 hΔ lam) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨-, -, hreg, hμ, hirr, hd, χ, Θ, hΘ, hformula⟩ := hπ
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱
  have hR := R.isInnerType_of_connectedSpace
  have hunit : π.IsUnitary := fun g => hd.1 ⟨g, h₀.ge trivial⟩
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hscalar := ((irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm).2 _ _ hHC).1 hR
  obtain ⟨ψ, hψ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hscalar
  obtain ⟨g, hg, hb, hne⟩ := compactCartanCharacterNonvanishing R (compactCartanExponential R)
    𝔱 h𝔱 lam hreg Θ hformula
  obtain ⟨t⟩ := exists_fullSliceCharacterTest h₀ hs hR hirr hunit hΘ hb
  have hf := t.isConjugationInvariantNear (hs := hs) hΘ
  have he : ψ = R.compactCartanCentralCharacter h𝔱 hΔ lam := by
    ext z
    apply mul_right_cancel₀ hne
    have h := t.rightEvaluation_of_centralAction h₀ hs hR hirr hunit hΘ ψ hψ z
    rw [show (R.fullSliceEquiv h₀).symm (g : G) = g from
      (R.fullSliceEquiv h₀).symm_apply_apply g] at h
    exact h.symm.trans (t.rightEvaluation_of_discreteSeriesFormula h𝔱 hΔ hpos hformula hg hb hf z)
  exact he ▸ hψ

end Langlands.RealReductive
