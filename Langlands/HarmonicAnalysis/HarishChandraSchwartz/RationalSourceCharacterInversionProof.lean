import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCharacterInversion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisSurjectivityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceConstantIndependenceProof
import Langlands.GroupScheme.Rational.SemistandardSpectralDynamicCoverageProof
import Langlands.GroupScheme.Rational.SemistandardSpectralFiberFinitenessProof

/-! # Proof that the source inputs and transports give VIII.1 (3) -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- VIII.1.1 at the source data gives (1) and (2) by VII.2.5; the three
transports give the association formula VII.2.4; together they give (3). -/
theorem rationalSourceCharacterInversionReduction :
    RationalSourceCharacterInversionReductionStatement.{u, uV} := by
  intro h htr F _ _ _ _ G _ _ hG S i hi ν hν K hK hPK hvertex N _ ρ hρ T _ a ha _ _ _ _ mu _ _
    d hmu hT hsw C hindex Q hd hQ
  obtain ⟨hE, hDens, hForm⟩ := htr
  have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, hprops, hKx⟩ := hvertex
    exact hKx ▸ hprops
  have hcompact : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, _, hKx⟩ := hvertex
    exact ⟨hspecial.2.1, hi, Z, D, x, hA.omegaCompatible, hx, hKx⟩
  have hhaar (p : SemistandardSpectralIndex i) :
      WavePacketPairing.SourceLeviQuotientHaar a mu (K := K) p := by
    unfold WavePacketPairing.SourceLeviQuotientHaar
    rw [hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  let := sourceAmbientHaar_isMulRightInvariant hG hK
  have hsynth : GlobalSynthesis.SchwartzMembershipStatement hG a ha mu d C.presentation hindex Q
      K hK hK hPK ρ :=
    GlobalSynthesis.schwartzMembership_of_componentContinuity hG a ha mu d C.presentation hindex
      Q K hK hK hPK ρ
      (h.1 F G hG S i hi ν hν K hK hPK hvertex N ρ hρ T a ha mu d hd hmu hindex
        C.presentation Q hQ)
  have hsurj := rationalSourceSynthesisSurjectivityReduction h F G hG S i hi ν hν K hK hPK
    hvertex N ρ hρ T a ha mu d hmu hindex C Q hsynth hspecial hd hQ
  let hdelta := rationalSemistandardModularNormalization hG hi
  obtain ⟨hinv, -, -, -⟩ :=
    rationalSourceSynthesisHypotheses a ha mu d hG C hi hν hK hPK ρ hsw hT hindex Q
      hd hQ h hρ hvertex hmu
  have ⟨hn, hdense⟩ := rationalSemistandardDensitySign hG hi a ha mu C.presentation Q
  have hfour := fourierInversion_of_synthesisSurjectivity hG a ha mu d hindex C Q hK hPK ρ hi hν
    hspecial hd hQ hsynth hsw hdelta hT hcompact hhaar hn hdense hinv hsurj
  have hquot : SourceMeasure.IntrinsicQuotientNormalization a mu d := by
    intro p
    rw [hd p]
    exact hhaar p
  have hassoc := Association.associationFormula_of_transport C K hK hindex Q hi
    semistandardSpectralDynamicCoverage semistandardSpectralFiberFiniteness
    (sourceConstantParabolicIndependence hG) ν hν hspecial hd hQ
    (hE F G hG S i hi ν hν K hK hPK hvertex T a ha mu d hd hmu C)
    (hDens F G hG S i hi ν hν K hK hPK hvertex T a ha mu d hd hmu C Q hQ) hquot
    (hForm F G hG S i hi ν hν K hK hPK hvertex T a ha mu d hd hmu C)
  exact characterInversion_of_fourierInversion hG hi hν hK hPK ρ hsw a ha mu d hdelta hT C
    hindex Q K hK hsynth hspecial hd hQ hassoc hfour

end Langlands.HarishChandraSchwartz
