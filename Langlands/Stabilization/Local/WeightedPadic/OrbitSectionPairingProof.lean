import Langlands.Stabilization.Local.WeightedPadic.OrbitSectionPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisTranslation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDensitySignProof
import Langlands.Representation.Smooth.DiscreteOrbitProof

/-! # Pairing the twisted translate of one normalized character integral -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace


variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace OrbitSection

variable (s : RationalSourceFourierData.{0,0} X.G)
  (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)

open scoped ComplexConjugate
open Plancherel RationalSemistandard.FourierInversion
open Aubert.General
attribute [local instance] rationalInducedNonarchimedean

private theorem character_eq_packet (h : SchwartzBruhat (rationalPoints X.G))
    (y : rationalPoints X.G) :
    orbitCharacter X s t h y = GlobalSynthesis.componentPacket s.reductive s.centerInclusion
      s.splitComponent s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex
      s.packets t (transform (X := X) s t h) y := by
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  exact (componentPacket_eq_characterOrbitIntegral s.reductive s.maximal s.generic s.compact_isCompact
    s.iwasawa s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent s.quotientHaar
    s.compactData s.normalization s.tempered s.comparison s.finiteIndex s.packets t
    (OrbitSelection.choose _ _ _ t) (rationalSchwartzOfTestFunction s.compact.isOpen
      s.compact_isCompact s.iwasawa s.embedding h) (transform (X := X) s t h).property y).symm

private theorem integral_eq_coefficient (h f : SchwartzBruhat (rationalPoints X.G))
    (g : rationalPoints X.G) :
    (∫ y, star (f y) * ((X.D.ω g : ℂ) * orbitCharacter X s t h
      ((rationalTwist X.α).conj g y)) ∂X.D.dg) =
    coefficient (X := X) s t (transform (X := X) s t h) (transform (X := X) s t f) g := by
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  let x := (rationalPoints.mapEquiv X.α g, g)
  let v := action (X := X) s t x (transform (X := X) s t h)
  let w := transform (X := X) s t f
  let packet := GlobalSynthesis.componentPacket s.reductive s.centerInclusion s.splitComponent
    s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets t v
  have hp (y : rationalPoints X.G) :
      orbitCharacter X s t h ((rationalTwist X.α).conj g y) = packet y := by
    rw [character_eq_packet]
    exact (GlobalSynthesis.componentPacket_translate s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData s.reductive s.comparison.presentation s.finiteIndex
      s.packets t x (transform (X := X) s t h) y).symm
  obtain ⟨hn, _⟩ := rationalSemistandardDensitySign s.reductive s.maximal s.centerInclusion
    s.splitComponent s.quotientHaar s.comparison.presentation s.packets
  have hint := WavePacketPairing.orbitProductIntegrability_of_compact_eq s.reductive
    s.centerInclusion s.splitComponent s.quotientHaar s.compactData s.comparison.presentation
    s.finiteIndex s.packets s.compact_isCompact s.iwasawa s.embedding s.maximal s.generic
    s.squareIntegrableWeight t (s.compactData_compact t.1)
  have hf := WavePacketPairing.packet_pairing_eq_componentForm s.reductive s.centerInclusion
    s.splitComponent s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets
    s.compact_isCompact s.iwasawa s.embedding s.maximal s.generic s.squareIntegrableWeight
    s.normalization s.tempered t hn hint v (rationalSchwartzOfTestFunction s.compact.isOpen
      s.compact_isCompact s.iwasawa s.embedding f) w.property
  rw [HarishChandraSchwartz.pairing_apply] at hf
  let dg := RationalDynamicSource.ambientHaar s.compact s.compact_isCompact
  let b := GlobalForm.componentForm s.reductive s.centerInclusion s.splitComponent s.quotientHaar
    s.compactData s.comparison.presentation s.finiteIndex s.packets t v w
  change (∫ y, conj (packet y) * f y ∂dg) = b at hf
  have hm : X.D.dg = Measure.haarScalarFactor X.D.dg dg • dg :=
    Measure.isMulLeftInvariant_eq_smul X.D.dg dg
  change _ = (Measure.haarScalarFactor X.D.dg dg : ℂ) * ((X.D.ω g : ℂ) * conj b)
  conv_lhs => rw [hm, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  apply congrArg ((Measure.haarScalarFactor X.D.dg dg : ℂ) * ·)
  rw [← hf, ← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [hp, map_mul, Complex.conj_conj]
  change conj (f y) * _ = _
  ring

/-- The smooth action has continuous matrix entries after restriction along
`g ↦ (α(g), g)`. -/
theorem continuous_coefficient (v w : Space (X := X) s t) :
    Continuous (coefficient (X := X) s t v w) := by
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have hsm : IsSmooth (action (X := X) s t) := by
    exact productInducedSmoothOrbitRepresentation_isSmooth (decomposition t.1)
      (isClosed_radical t.1) (chosenLeviModel t.1).normCharacters
      (orbitRepresentative (chosenLeviModel t.1) (s.centerInclusion t.1) (s.splitComponent t.1)
        (s.quotientHaar t.1) t.2)
      (s.compactData t.1).compact (isClosed_parabolic t.1) (s.compactData t.1).isCompact
      (chosenLeviModel t.1).continuous_normCharacters (s.compactData t.1).projection_continuous
      (s.compactData t.1).factorization (chosenLeviModel t.1).unitaryCoordinates.toMulEquiv
      (chosenLeviModel t.1).unitaryCoordinates_hasLaurent
  let : TopologicalSpace (Space (X := X) s t) := ⊥
  let : DiscreteTopology (Space (X := X) s t) := discreteTopology_bot _
  have hv := (isSmoothVector_iff_continuous_orbitMap (action (X := X) s t) v).mp (hsm v)
  have hc : Continuous (fun g : rationalPoints X.G => (rationalPoints.mapEquiv X.α g, g)) :=
    (Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F X.α.hom.hom.hom).prodMk
      continuous_id
  have hb : Continuous (fun u : Space (X := X) s t => GlobalForm.componentForm s.reductive
      s.centerInclusion s.splitComponent s.quotientHaar s.compactData s.comparison.presentation
      s.finiteIndex s.packets t u w) := continuous_of_discreteTopology
  exact continuous_const.mul (X.D.continuous.mul (hb.comp (hv.comp hc)).star)

end OrbitSection

open OrbitSection

theorem orbitSectionPairing : OrbitSectionPairing := by
  intro F _ _ _ _ _ X hX s t h f
  let H := coefficient (X := X) s t (transform (X := X) s t h) (transform (X := X) s t f)
  have hi := OrbitSection.integral_eq_coefficient (X := X) s t h f
  have hrep (g : rationalPoints X.G) : H (QuotientGroup.mk (s := fixedCenter X) g).out = H g := by
    let g' := (QuotientGroup.mk (s := fixedCenter X) g).out
    have he : QuotientGroup.mk (s := fixedCenter X) g' = QuotientGroup.mk g := Quotient.out_eq _
    let z := g⁻¹ * g'
    have hz : z ∈ fixedCenter X := QuotientGroup.eq.mp he.symm
    have hw : X.D.ω z = 1 := fixedCenter_le_ker X hX hz
    have hc (y : rationalPoints X.G) : (rationalTwist X.α).conj z y = y := fixedCenter_le X y hz
    have hg : g' = g * z := (mul_inv_cancel_left g g').symm
    change H g' = H g
    rw [hg]
    exact (hi (g * z)).symm.trans (by simp only [map_mul, hw, mul_one, TwistedSpace.conj_mul, hc]; exact hi g)
  refine ⟨hi, ?_, hrep⟩
  apply QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
  change Continuous (fun g => H (QuotientGroup.mk (s := fixedCenter X) g).out)
  simp_rw [hrep]
  exact continuous_coefficient (X := X) s t _ _

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
