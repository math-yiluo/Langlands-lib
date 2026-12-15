import Langlands.BaseChange.Unitary.SimilitudeFullOrbitalMeasures
import Langlands.BaseChange.Unitary.SimilitudeDiagonalHaarComparisonProof
import Langlands.TraceFormula.FullFactorTwistedOrbital
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Orbital integrals under the norm-one decomposition -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open private diagonal_isHaar from Langlands.BaseChange.Unitary.SimilitudeDiagonalHaarComparisonProof

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true

theorem similitudeFullOrbitalMeasures : SimilitudeFullOrbitalMeasures := by
  intro k _ _ G _ _ i d T A Z X Y Θ θ hΘ hθ hZ hY m x
  let := d.finiteIndex
  let := d.rightInvariant
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let := positiveIsTopologicalGroup k T PUnit e
  let := positiveLocallyCompactSpace k T PUnit e
  let := positiveSecondCountableTopology k T PUnit e
  let α := normalizedPositiveHaarMeasure k G T i d.injective PUnit e d.central
  let : α.IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure k G T i d.injective PUnit e d.central
  let : α.IsMulRightInvariant := normalizedPositiveHaarMeasure_isMulRightInvariant k G T i d.injective PUnit e d.central
  let := ambientHaar_isMulRightInvariant k G T i d.injective PUnit e d.central
  let := diagonal_isHaar k
  let : (similitudeDiagonalHaar k).IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul (similitudeDiagonalHaar k) α]
    infer_instance
  let c := Measure.haarScalarFactor α (similitudeDiagonalHaar k)
  have hα : α = c • similitudeDiagonalHaar k := Measure.isMulLeftInvariant_eq_smul _ _
  let D := normOneDecompositionMulEquiv k G T i d.injective PUnit e d.central
  have hD (a : A) (y : Y) : Θ (D (a, y)) = D (a, θ y) := by
    change Θ (Z a * y.val) = Z a * (θ y).val
    rw [map_mul, hZ, hY]
  have h1 (y : Y) : D (1, y) = y.val := by
    change Z 1 * y.val = y.val
    rw [map_one, one_mul]
  have hx := (h1 x).symm
  have hC := isClosed_twistedCentralizer θ hθ x
  have hB := isClosed_twistedCentralizer Θ hΘ x.val
  let : LocallyCompactSpace (twistedCentralizer θ x) := hC.locallyCompactSpace
  let : LocallyCompactSpace (twistedCentralizer Θ x.val) := hB.locallyCompactSpace
  let : SigmaCompactSpace (twistedCentralizer θ x) := hC.sigmaCompactSpace
  let : SigmaCompactSpace (twistedCentralizer Θ x.val) := hB.sigmaCompactSpace
  let : SecondCountableTopology (twistedCentralizer Θ x.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let := m.centralizerHaar x
  let := m.centralizerRightInvariant x
  let : SigmaFinite (m.centralizer x) := SigmaFinite.of_isFiniteMeasureOnCompacts _
  let E := fullFactorCentralizerProductEquiv D Θ θ hD x x.val hx
  let M := fullFactorCentralizerMeasure D Θ θ hD x x.val hx (similitudeDiagonalHaar k) (m.centralizer x)
  have hM : M = Measure.map E ((similitudeDiagonalHaar k).prod (m.centralizer x)) :=
    fullFactorCentralizerMeasure_eq_map ..
  let : M.IsHaarMeasure := by
    rw [hM]
    exact E.isHaarMeasure_map _
  let : M.IsMulRightInvariant := fullFactorCentralizerMeasure_rightInvariant ..
  obtain ⟨ν, hν⟩ := compatibleMeasureExists _ hB Measure.haar M
  refine ⟨E, M, ν, fun _ => rfl, hM, inferInstance, inferInstance, hν, ?_⟩
  let M' := fullFactorCentralizerMeasure D Θ θ hD x x.val hx α (m.centralizer x)
  let Q := fullFactorOrbitQuotient D Θ θ hD x x.val hx
  have hM' : M' = c • M := by
    rw [show M' = Measure.map E (α.prod (m.centralizer x)) from fullFactorCentralizerMeasure_eq_map ..,
      hα, Measure.prod_smul_left, Measure.map_smul _ (show Measurable (E : _ → _) from E.continuous.measurable).aemeasurable, hM]
  have h := isCompatible_fullFactor D Θ θ hD x x.val hx hC α Measure.haar (m.centralizer x)
    (m.quotient x) (m.compatible x)
  change IsCompatible (twistedCentralizer Θ x.val)
    (Measure.map (normOneDecomposition k G T i d.injective PUnit e) (α.prod Measure.haar))
    M' (Measure.map Q (m.quotient x)) at h
  rw [map_normalizedPositiveHaarMeasure_prod k G T i d.injective PUnit e d.central] at h
  have hq := IsCompatible.smul_eq_smul hB hν h (a := 1) (one_smul _ _).symm hM'
  rw [one_smul] at hq
  intro f
  let F : X → ℂ := fun z => ∫ a, f (Z a * z) ∂similitudeDiagonalHaar k
  have hav (y : Y) : similitudeCentralAverage k G i d f y = c • F (D (1, y)) := by
    change (∫ a, f (Z a * y.val) ∂α) = _
    rw [hα, integral_smul_nnreal_measure, h1]
  rw [← hq]
  change _ = twistedOrbitalIntegral Θ x.val (c • Measure.map Q (m.quotient x)) F
  calc
    _ = c • twistedOrbitalIntegral θ x (m.quotient x) (fun y => F (D (1,y))) := by
      unfold SimilitudeLocalOrbitalMeasures.value twistedOrbitalIntegral
      rw [NNReal.smul_def, ← integral_smul]
      congr 1
      funext q
      induction q using Quotient.inductionOn with
      | h y => exact hav _
    _ = _ := by
      rw [← twistedOrbitalIntegral_fullFactor D Θ θ hD x x.val hx (m.quotient x) F]
      unfold twistedOrbitalIntegral
      rw [integral_smul_nnreal_measure]

end Langlands.BaseChange.Unitary
