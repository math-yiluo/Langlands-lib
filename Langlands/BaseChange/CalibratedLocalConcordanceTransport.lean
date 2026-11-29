import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # Transporting a calibrated local comparison to concordance -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uModel vModel

private theorem orbitalIntegral_pushforward_pullback {Source Target : Type*}
    [Group Source] [Group Target] [TopologicalSpace Source] [TopologicalSpace Target]
    (model : Source ≃ₜ* Target) (twist : Source →* Source) (modelTwist : Target →* Target)
    (intertwines : ∀ point, model (twist point) = modelTwist (model point)) (element : Source)
    (quotient : Measure (LeftQuotient (twistedCentralizer twist element))) (test : Source → ℂ) :
    twistedOrbitalIntegral modelTwist (model element)
      (quotient.map (twistedOrbitQuotientEquiv model twist modelTwist intertwines element))
      (test ∘ model.symm) =
        twistedOrbitalIntegral twist element quotient test := by
  have h := (integrable_and_twistedOrbitalIntegral_map_equiv model twist modelTwist intertwines
    element quotient (test ∘ model.symm)).2
  rw [show (test ∘ model.symm) ∘ model = test from
    funext fun point => congrArg test (model.symm_apply_apply point)] at h
  exact h

/-- A comparison in two local group models that transfers orbital equality
from the first test pair to the second transfers `ConcordAt` as well. -/
def CalibratedLocalConcordanceTransportStatement : Prop :=
  ∀ (Lower : Type u) [Field Lower] [TopologicalSpace Lower] [IsTopologicalRing Lower]
    (Upper : Type v) [CommRing Upper] [Algebra Lower Upper] [TopologicalSpace Upper]
    [IsTopologicalRing Upper] (sigma : Upper ≃ₐ[Lower] Upper) (degree rank : ℕ)
    [MeasurableSpace (GeneralLinear rank Lower)] [BorelSpace (GeneralLinear rank Lower)]
    [MeasurableSpace (GeneralLinear rank Upper)] [BorelSpace (GeneralLinear rank Upper)]
    (OrdinaryModel : Type uModel) (TwistedModel : Type vModel)
    [Group OrdinaryModel] [Group TwistedModel]
    [TopologicalSpace OrdinaryModel] [TopologicalSpace TwistedModel]
    [IsTopologicalGroup OrdinaryModel] [IsTopologicalGroup TwistedModel]
    [MeasurableSpace OrdinaryModel] [MeasurableSpace TwistedModel]
    [BorelSpace OrdinaryModel] [BorelSpace TwistedModel]
    (ordinaryEquiv : GeneralLinear rank Lower ≃ₜ* OrdinaryModel)
    (twistedEquiv : GeneralLinear rank Upper ≃ₜ* TwistedModel)
    (ordinaryTwist : OrdinaryModel →* OrdinaryModel) (twistedTwist : TwistedModel →* TwistedModel),
    (∀ point, ordinaryEquiv point = ordinaryTwist (ordinaryEquiv point)) →
    (∀ point, twistedEquiv (entrywiseAut sigma rank point) = twistedTwist (twistedEquiv point)) →
    ∀ (lowerMeasure : Measure (GeneralLinear rank Lower))
      (upperMeasure : Measure (GeneralLinear rank Upper))
      (gamma : GeneralLinear rank Lower) (delta : GeneralLinear rank Upper)
      (lowerTest : Bool → GeneralLinear rank Lower → ℂ)
      (upperTest : Bool → GeneralLinear rank Upper → ℂ),
    ConcordAt sigma degree lowerMeasure upperMeasure (upperTest false) (lowerTest false) delta gamma →
    let lowerModelMeasure := lowerMeasure.map ordinaryEquiv
    let upperModelMeasure := upperMeasure.map twistedEquiv
    let ordinaryCentralizer := twistedCentralizer ordinaryTwist (ordinaryEquiv gamma)
    let twistedCent := twistedCentralizer twistedTwist (twistedEquiv delta)
    (∀ (ordinaryMeasure : Measure ordinaryCentralizer) [ordinaryMeasure.IsHaarMeasure]
      [ordinaryMeasure.IsMulRightInvariant]
      (twistedMeasure : Measure twistedCent) [twistedMeasure.IsHaarMeasure]
      [twistedMeasure.IsMulRightInvariant]
      (ordinaryQuotient : Measure (LeftQuotient ordinaryCentralizer))
      (twistedQuotient : Measure (LeftQuotient twistedCent)),
      IsCompatible ordinaryCentralizer lowerModelMeasure ordinaryMeasure ordinaryQuotient →
      IsCompatible twistedCent upperModelMeasure twistedMeasure twistedQuotient →
      let ordinaryValue (test : Bool) :=
        twistedOrbitalIntegral ordinaryTwist (ordinaryEquiv gamma) ordinaryQuotient
          (lowerTest test ∘ ordinaryEquiv.symm)
      let twistedValue (test : Bool) :=
        twistedOrbitalIntegral twistedTwist (twistedEquiv delta) twistedQuotient
          (upperTest test ∘ twistedEquiv.symm)
      twistedValue false = ordinaryValue false → twistedValue true = ordinaryValue true) →
    ConcordAt sigma degree lowerMeasure upperMeasure (upperTest true) (lowerTest true) delta gamma

theorem calibratedLocalConcordanceTransport :
    CalibratedLocalConcordanceTransportStatement.{u, v, uModel, vModel} := by
  intro Lower _ _ _ Upper _ _ _ _ sigma degree rank _ _ _ _ OrdinaryModel TwistedModel
    _ _ _ _ _ _ _ _ _ _ ordinaryEquiv twistedEquiv ordinaryTwist twistedTwist
    hOrdinary hTwisted lowerMeasure upperMeasure gamma delta lowerTest upperTest hCalibration
    lowerModelMeasure upperModelMeasure ordinaryCentralizer twistedCent hCompare
    upperCentralizerMeasure _ _ lowerCentralizerMeasure _ _ upperQuotient lowerQuotient
    hUpperQuotient hLowerQuotient hAssociated
  let lowerTwist := MonoidHom.id (GeneralLinear rank Lower)
  let upperTwist : GeneralLinear rank Upper →* GeneralLinear rank Upper := entrywiseAut sigma rank
  let lowerCentEquiv := twistedCentralizerEquiv ordinaryEquiv lowerTwist ordinaryTwist
    hOrdinary gamma
  let upperCentEquiv : sigmaCentralizer sigma rank delta ≃ₜ* twistedCent :=
    twistedCentralizerEquiv twistedEquiv upperTwist twistedTwist hTwisted delta
  let lowerCentMeasure := lowerCentralizerMeasure.map lowerCentEquiv
  let upperCentMeasure := upperCentralizerMeasure.map upperCentEquiv
  let : lowerCentMeasure.IsHaarMeasure := lowerCentEquiv.isHaarMeasure_map lowerCentralizerMeasure
  let : upperCentMeasure.IsHaarMeasure := upperCentEquiv.isHaarMeasure_map upperCentralizerMeasure
  let : lowerCentMeasure.IsMulRightInvariant := isMulRightInvariant_map lowerCentEquiv lowerCentralizerMeasure
  let : upperCentMeasure.IsMulRightInvariant := isMulRightInvariant_map upperCentEquiv upperCentralizerMeasure
  let lowerModelQuotient := lowerQuotient.map
    (twistedOrbitQuotientEquiv ordinaryEquiv lowerTwist ordinaryTwist hOrdinary gamma)
  let upperModelQuotient := upperQuotient.map
    (twistedOrbitQuotientEquiv twistedEquiv upperTwist twistedTwist hTwisted delta)
  have hLowerCompatible := isCompatible_map_twistedOrbit ordinaryEquiv lowerTwist ordinaryTwist
    hOrdinary gamma lowerMeasure lowerCentralizerMeasure lowerQuotient hLowerQuotient
  let upperSourceMeasure : Measure (twistedCentralizer upperTwist delta) :=
    upperCentralizerMeasure
  let : upperSourceMeasure.IsMulRightInvariant :=
    inferInstanceAs upperCentralizerMeasure.IsMulRightInvariant
  have hUpperCompatible := isCompatible_map_twistedOrbit twistedEquiv upperTwist twistedTwist
    hTwisted delta upperMeasure upperSourceMeasure upperQuotient hUpperQuotient
  have hLowerValue (test : Bool) := orbitalIntegral_pushforward_pullback ordinaryEquiv
    lowerTwist ordinaryTwist hOrdinary gamma lowerQuotient (lowerTest test)
  have hUpperValue (test : Bool) := orbitalIntegral_pushforward_pullback twistedEquiv
    upperTwist twistedTwist hTwisted delta upperQuotient (upperTest test)
  have hFirst := hCalibration upperCentralizerMeasure lowerCentralizerMeasure upperQuotient
    lowerQuotient hUpperQuotient hLowerQuotient hAssociated
  have hSecond := hCompare lowerCentMeasure upperCentMeasure lowerModelQuotient upperModelQuotient
    hLowerCompatible hUpperCompatible ((hUpperValue false).trans (hFirst.trans (hLowerValue false).symm))
  exact (hUpperValue true).symm.trans (hSecond.trans (hLowerValue true))

end Langlands.BaseChange
