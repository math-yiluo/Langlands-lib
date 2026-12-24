import Langlands.Endoscopy.Classification.LocalPrincipalTerms
import Langlands.Endoscopy.Classification.AubertRational
import Langlands.Analysis.Local.LeftQuotientProduct
import Langlands.BaseChange.TwistedLocalDescent.LocalHelpers
import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry

/-! # The Haar conditions on the groups used for principal descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open PrincipalCuts SimultaneousTransfer Langlands.GroupScheme Aubert.General
open scoped PointInstances
universe u v w i g r o a b d k

namespace LocalGroup

/-- A realization of the given topological group as the rational points of
a connected reductive group over the indicated local field. -/
inductive ReductivePoints (L : LocalGroup.{g}) (F : Type k) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop where
  | ofEquiv {T : GroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
      [LocallyOfFiniteType T.X.hom] (hT : IsConnectedReductive T)
      (e : L.X ≃ₜ* rationalPoints T) : ReductivePoints L F

theorem ReductivePoints.haar {L : LocalGroup.{g}} {F : Type k} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h : L.ReductivePoints F) :
    L.haar.IsMulRightInvariant ∧ SecondCountableTopology L.X := by
  cases h with
  | @ofEquiv T _ _ hT e =>
    let := hT.isAffineHom
    let := hT.smooth
    let : NonarchimedeanGroup (rationalPoints T) := Plancherel.rationalPoints_nonarchimedeanGroup T
    have : (Measure.haar (G := rationalPoints T)).IsMulRightInvariant :=
      HarishChandraSchwartz.isMulRightInvariant_of_modularCharacter_eq_one _
        (RationalPointFamily.rationalReductiveUnimodularity F T hT standardCocharacter)
    exact ⟨QuotientIntegration.isMulRightInvariant_of_continuousMulEquiv e Measure.haar L.haar,
      e.toHomeomorph.secondCountableTopology⟩

end LocalGroup

namespace PacketTable.GLComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_t2Space

theorem ambientHaar (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H) :
    (D.gl x).glGroup.haar.IsMulRightInvariant ∧ SecondCountableTopology (D.gl x).glGroup.X := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let T := Langlands.GeneralLinear x.G.degree E.Carrier
  let : SecondCountableTopology T := H.generalLinearSecondCountableTopology _
  let : MeasurableSpace T := borel _
  let : BorelSpace T := ⟨rfl⟩
  have : (Measure.haar (G := T)).IsMulRightInvariant :=
    BaseChange.TwistedLocalDescent.isMulRightInvariant_generalLinear _
  exact ⟨QuotientIntegration.isMulRightInvariant_of_continuousMulEquiv Y.target.symm
    Measure.haar (D.gl x).glGroup.haar, Y.target.symm.toHomeomorph.secondCountableTopology⟩

theorem CutLevi.haar {s} (P : Y.CutLevi s) :
    P.M.haar.IsMulRightInvariant ∧ SecondCountableTopology P.M.X := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let A := Aubert.ActualCutComplex.shape s
  let T := A.Levi E.Carrier
  let : ∀ j : Fin A.length, SecondCountableTopology (Langlands.GeneralLinear (A.size j) E.Carrier) :=
    fun j => H.generalLinearSecondCountableTopology _
  let : SecondCountableTopology T := inferInstance
  let : MeasurableSpace T := borel _
  let : BorelSpace T := ⟨rfl⟩
  have : (Measure.haar (G := T)).IsMulRightInvariant :=
    BaseChange.TwistedLeviPaleyWiener.levi_haar_rightInvariant A _
  exact ⟨QuotientIntegration.isMulRightInvariant_of_continuousMulEquiv P.e Measure.haar P.M.haar,
    P.e.toHomeomorph.secondCountableTopology⟩

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
