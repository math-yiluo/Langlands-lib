import Langlands.Endoscopy.Classification.BlockStringsProof
import Langlands.Correspondence.AssemblyTwist
import Langlands.Correspondence.AssemblyUniqueness
import Langlands.Representation.Classification.SpehPairComplexTwist
import Langlands.Representation.Classification.TadicSocleIndependence

/-! # Determinant twists of the two strings of a Weil block -/

noncomputable section
namespace Langlands.Endoscopy.Classification.WeilRow
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe f h
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p} {n m : ℕ}
    (R : WeilRow F n) (S : WeilRow F m) {e : ReciprocityCandidate F}
    {c : SupercuspidalMap.{f,0,max f h} F}

/-- First center the special segment. -/
def centered (c : SupercuspidalMap.{f,0,max f h} F) :=
  let Δ := segmentOf F c R.weilClass R.m
  Δ.twist (-(((Δ.length : ℝ) - 1) / 2))

/-- Then form the Arthur string of the given length. -/
def spehLabel (c : SupercuspidalMap.{f,0,max f h} F) (k : ℕ) :=
  spehSegmentMultisegment (R.centered c) k

/-- Every irreducible quotient allowed by `Matches` has this label. -/
theorem spehHead (hc : SupercuspidalDeterminantCompatibility F e c) {k : ℕ}
    {D : SpehDatum.{f,h} F F.canonicalTopologicalData} (hm : R.Matches c k D) :
    letI := F.canonicalTopologicalData.topology
    ∀ π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear D.degree F.Carrier),
    IsIrreducibleQuotient D.centeredInduced.representation π.representation →
      (R.spehLabel c k).IsLanglandsHead π := by
  let T := F.canonicalTopologicalData
  let := T.topology
  intro π hπ
  have hd := (R.discrete hc hm).2
  obtain ⟨hk,γ,hγ,hr,hδ⟩ := hm
  let Δ := segmentOf F c R.weilClass R.m
  have hh : T.IsSegmentHead (R.centered c) (hr ▸ D.delta) := by
    rw [hδ]
    exact (segmentConstituentRealTwistCompatibility.{f,max f h} F T Δ _ γ).2.1.mp hγ
  obtain ⟨σ,hσ⟩ := spehExistenceUniqueness.{f,h} F T D hd
  obtain ⟨i⟩ := hσ.2.2 π hπ
  have hs := SpehDatum.IsSpeh.isLanglandsHead D (R.centered c) hr.symm hh hσ
  rw [← hk]
  exact Langlands.Classification.Multisegment.IsLanglandsHead.of_iso hs i.symm

/-- Compare the underlying Weil classes without choosing identical
realizations. The Deligne lengths agree. -/
structure TwistBy (e : ReciprocityCandidate F) (χ : QuasiCharacter F) : Prop where
  rank : R.d = S.d
  length : R.m = S.m
  weil : weilClassForget F (n := R.d.succPNat) (FiniteRepresentation.continuousIrreducibleTwistEquiv
    (LocalFactor.RankOne.weilCharacter F e χ) (R.d + 1) R.weilClass) =
      weilClassForget F S.weilClass

variable {R S} {χ : QuasiCharacter F}

theorem TwistBy.label (r : R.TwistBy S e χ) (ht : SupercuspidalTwistCompatibility F e c)
    (k : ℕ) :
    letI := F.canonicalTopologicalData.topology
    (R.spehLabel c k).map (segmentCharacterTwist χ.toMonoidHom
      (AssemblyTwist.isOpen_ker_quasiCharacter F χ)) = S.spehLabel c k := by
  let := F.canonicalTopologicalData.topology
  let σ : IrreducibleWeilClass.{f,0} F R.d.succPNat :=
    FiniteRepresentation.continuousIrreducibleTwistEquiv
      (LocalFactor.RankOne.weilCharacter F e χ) (R.d + 1) R.weilClass
  have he := AssemblyUniqueness.segmentOf_eq_of F c σ S.weilClass r.rank r.weil r.length
  have hχ := AssemblyTwist.isOpen_ker_quasiCharacter F χ
  have hb : segmentCharacterTwist χ.toMonoidHom hχ (segmentOf F c R.weilClass R.m) =
      segmentOf F c σ R.m := by
    simp only [segmentCharacterTwist,cuspidalCharacterTwist,segmentOf,cuspidalDatumOf]
    congr 2
    exact ((isSupercuspidalCharacterTwist_iff_eq_twist F χ _ _ _).mp (ht _ R.weilClass χ)).symm
  unfold spehLabel centered
  rw [SpehPair.spehSegmentMultisegment_characterTwist,SpehPair.segmentCharacterTwist_twist,hb,he]
  simp only [segmentOf,r.length]

/-- Compare heads on a common general linear group. -/
theorem TwistBy.equiv (r : R.TwistBy S e χ) (ht : SupercuspidalTwistCompatibility F e c)
    {k d : ℕ} :
    letI := F.canonicalTopologicalData.topology
    ∀ π τ : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear d F.Carrier),
      (R.spehLabel c k).IsLanglandsHead π → (S.spehLabel c k).IsLanglandsHead τ →
      Nonempty (τ.representation.Equiv
        (twist (χ.toMonoidHom.comp Langlands.GeneralLinear.determinant) π.representation)) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  intro π τ hπ hτ
  have hχ := AssemblyTwist.isOpen_ker_quasiCharacter F χ
  let π' := π.twist (χ.toMonoidHom.comp Langlands.GeneralLinear.determinant)
    (hχ.preimage (T.generalLinearDeterminant d).continuous)
  have h' := (characterTwist_forward χ.toMonoidHom hχ d (R.spehLabel c k) π π'
    (Representation.Equiv.refl _)).2 hπ
  rw [r.label ht] at h'
  obtain ⟨i⟩ := AssemblyUniqueness.nonempty_iso_of_isLanglandsHead.{f,h} hτ h'
  exact ⟨SmoothRep.equivOfIso i⟩

end Langlands.Endoscopy.Classification.WeilRow
