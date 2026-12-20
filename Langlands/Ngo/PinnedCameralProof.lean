import Langlands.Ngo.PinnedCameral
import Langlands.Ngo.CameralTwistedFixedProof
import Langlands.Ngo.PinnedCentralizerProof
import Langlands.Ngo.TwistedRegularOrbitProof
import Langlands.Ngo.CameralTwistedComparisonProof

/-! # Existence of the pinned cameral model of the regular centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.Ngo.ToralTwist
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Ngo

variable {D : BasedDatum.{u,u,u}} {k : Type u} [Field k]
    {S : Scheme.{u}} {f : S ⟶ Spec (.of k)}
    {G : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist f G (basedAutomorphisms D.datum D.base).subtype}
    {B : PinnedForm D f G}
    {χ : vectorScheme (splitGroup D k) ⟶ toralBase k (splitPinning D k).rootDatum}
    {ε : toralBase k (splitPinning D k).rootDatum ⟶ vectorScheme (splitGroup D k)}
    {q : (baseChange χ.left).obj (regularCentralizer (adjointAction (splitGroup D k)) ε) ⟶
      universalCentralizer (adjointAction (splitGroup D k))}
    (K : PinnedKostant D χ ε A B)
    (C : K.pair.Centralizer (β := (splitOuterEquiv D k).toMonoidHom) q)

namespace PinnedKostant

/-- The cameral model of a pinned centralizer: some fixed group and root
subgroup, with the unique normalized comparison of the Kostant centralizer. -/
def cameralModel (hg : GoodCharacteristic k D.base)
    (ho : TwistedRegularOrbitStatement.{u,u,u,u})
    (hc : CameralTwistedComparisonStatement.{u,u,u,u}) : K.CameralModel C := by
  let F := (cameralTwistedFixed k D.datum D.base hg f G _ A).some
  let R := (cameralTwistedRoot k D.datum D.base hg f G _ A F).some
  have hg' := (goodCharacteristic_split_iff k D).mpr hg
  have h : ∃! d : K.pair.centralizer ≅ R.group.toGrp,
      K.pair.IsCameralEvaluation (R.evaluation d) := by
    refine hc hg' ?_ K.pair F R
    intro d x
    let e := splitDatumEquiv D k
    change e.weightEquiv (e.symm.weightEquiv (d.val.weightEquiv (e.symm.weightEquiv.symm x))) =
      d.val.weightEquiv (e.weightEquiv x)
    rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  exact
    { fixed := F
      root := R
      iso := h.exists.choose
      normalized := h.exists.choose_spec
      unique := fun i hi => h.unique hi h.exists.choose_spec
      regular := K.pair.regularSemisimple_le_regular hg' ho
      charts := cameralRegularEvaluation k D.datum D.base hg f G _ A _ _
        (.inr (R.evaluation_isRoot _)) }

end PinnedKostant

/-- `PinnedCameralStatement` from the pinned centralizer statement, the
regular orbit statement and the twisted cameral comparison. -/
theorem pinnedCameral_of (hP : PinnedCentralizerStatement.{u})
    (ho : TwistedRegularOrbitStatement.{u,u,u,u})
    (hc : CameralTwistedComparisonStatement.{u,u,u,u}) : PinnedCameralStatement.{u} := by
  intro k _ D hg
  obtain ⟨χ, ε, q, hχ, hε, hq, h⟩ := hP k D hg
  refine ⟨χ, ε, q, hχ, hε, hq, fun f ρ => ?_⟩
  obtain ⟨hA, hB, hK⟩ := h f ρ
  exact ⟨hA, hB, fun A B => ⟨(hK A B).1, fun K =>
    ⟨(hK A B).2 K, fun C => ⟨K.cameralModel C hg ho hc⟩⟩⟩⟩

/-- Every pinned centralizer has a pinned cameral model. -/
theorem pinnedCameral : PinnedCameralStatement.{u} :=
  pinnedCameral_of pinnedCentralizer twistedRegularOrbit cameralTwistedComparison

end Langlands.Ngo

#print axioms Langlands.Ngo.pinnedCameral
