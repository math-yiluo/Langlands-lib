import Langlands.Ngo.CameralLieCentralizer
import Langlands.Ngo.CameralTorusTransfer
import Langlands.Ngo.CameralTwistedTransferProof
import Langlands.Ngo.CameralTwistedRootProof

/-! # Endoscopic transfer on the stabilizers of regular semisimple Lie sections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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
    (K : PinnedKostant D χ ε A B)

namespace PinnedKostant

/-- Cameral evaluation and the comparison with the universal stabilizer
for the given pinned form, with its specified outer action. -/
abbrev CameralData := K.pair.CameralData (β := (splitOuterEquiv D k).toMonoidHom)

variable (hg : GoodCharacteristic k D.base)
    (ho : TwistedRegularOrbitStatement.{u,u,u,u})
    (hf : CameralTwistedFixedStatement.{u,u,u,u})
    (hc : CameralTwistedComparisonStatement.{u,u,u,u})
    (m : (baseChange K.pair.pair.characteristic.left).obj K.pair.centralizer ⟶
      stabilizerGroup K.lie.adjointAction)
    (hm : IsSectionExtension K.lie.adjointAction K.pair.pair.characteristic
      K.pair.pair.sectionMap K.pair.regular m)

/-- Retain the given morphism to the universal stabilizer in the cameral description. -/
def cameralOfComparison : K.CameralData := by
  refine K.pair.cameralDataOfComparison (β := (splitOuterEquiv D k).toMonoidHom)
    ((goodCharacteristic_split_iff k D).mpr hg) ?_ ho hf cameralTwistedRoot hc m hm
  intro d x
  let e := splitDatumEquiv D k
  change e.weightEquiv (e.symm.weightEquiv (d.val.weightEquiv (e.symm.weightEquiv.symm x))) =
    d.val.weightEquiv (e.weightEquiv x)
  rw [show e.symm.weightEquiv = e.weightEquiv.symm by ext; rfl,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

theorem cameralOfComparison_comparison : (K.cameralOfComparison hg ho hf hc m hm).comparison = m :=
  rfl

end PinnedKostant

namespace TorsorDatum.IsTransfer

variable {K} {d : TorsorDatum D G} {E : d.Associated}
    {A' : ToralTwist f E.Q (basedAutomorphisms d.H.datum d.H.base).subtype}
    {B' : PinnedForm d.H f E.Q}
    {χ' : vectorScheme (splitGroup d.H k) ⟶ toralBase k (splitPinning d.H k).rootDatum}
    {ε' : toralBase k (splitPinning d.H k).rootDatum ⟶ vectorScheme (splitGroup d.H k)}
    {K' : PinnedKostant d.H χ' ε' A' B'}
    {ν : A'.base.bundle ⟶ A.base.bundle} (hν : d.IsTransfer E A A' ν)
    (hg : GoodCharacteristic k D.base) (H : K.CameralData) (H' : K'.CameralData)

include hg in
/-- The two actual Kostant centralizers admit the normalized transfer of
Proposition 2.5.1, including over the discriminant. -/
theorem onKostant : Cameral.HasTransfer hν.framed H.evaluation H'.evaluation :=
  hν.onRootGroups cameralTwistedTransfer hg H.root H'.root

variable {Z : Scheme.{u}} {g : Z ⟶ S} {c : Over.mk g ⟶ A'.base.bundle}
    {x : Over.mk g ⟶ K.lie.X} {x' : Over.mk g ⟶ K'.lie.X}
    (hx : x ≫ K.pair.pair.characteristic = c ≫ ν)
    (hx' : x' ≫ K'.pair.pair.characteristic = c)
    (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤)

/-- Transfer between the centralizers of two Lie sections with matching
characteristic parameters over the ambient regular semisimple locus. -/
def stabilizerIso : fibreGroup K.lie.adjointAction x ≅ fibreGroup K'.lie.adjointAction x' := by
  let r := hν.onKostant hg H H'
  have := r.atParameter_isIso c.left hc
  exact (H.transport hx hc).symm ≪≫ asIso (r.atParameter c.left) ≪≫
    H'.transport hx' (hν.framed.regular hc)

variable {W : A.Weyl} {V : A'.Weyl} (L : CameralTorus W (c ≫ ν)) (L' : CameralTorus V c)

/-- The stabilizer comparison intertwines both identifications with cameral tori. -/
theorem stabilizerIso_comm :
    hν.stabilizerIso hg H H' hx hx' hc ≪≫ H'.cameralIso hx' (hν.framed.regular hc) L' =
      H.cameralIso hx hc L ≪≫ (hν.onKostant hg H H').torusIso H.charts H'.charts
        hc (hν.framed.regular hc) L L' := by
  simp only [stabilizerIso, KostantPair.CameralData.cameralIso, Cameral.HasTransfer.torusIso,
    Iso.trans_assoc, Iso.self_symm_id_assoc]

/-- A normalized comparison of the two cameral tori gives the same
stabilizer isomorphism, for every choice of the torus models. -/
theorem stabilizerIso_eq (i : L.group.toGrp ≅ L'.group.toGrp)
    (hi : Cameral.MatchesTori hν.framed L L' i.hom) :
    hν.stabilizerIso hg H H' hx hx' hc =
      H.cameralIso hx hc L ≪≫ i ≪≫ (H'.cameralIso hx' (hν.framed.regular hc) L').symm := by
  rw [(hν.onKostant hg H H').torusIso_unique H.charts H'.charts hc
    (hν.framed.regular hc) L L' (d.positive.goodCharacteristic hg) i hi,
    ← Iso.trans_assoc, ← hν.stabilizerIso_comm hg H H' hx hx' hc L L',
    Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Normalization on all common frames for every realization of the tori. -/
def MatchesStabilizers
    (j : fibreGroup K.lie.adjointAction x ≅ fibreGroup K'.lie.adjointAction x') : Prop :=
  ∀ {W : A.Weyl} {V : A'.Weyl} (L : CameralTorus W (c ≫ ν)) (L' : CameralTorus V c),
    Cameral.MatchesTori hν.framed L L' ((H.cameralIso hx hc L).symm ≪≫ j ≪≫
      H'.cameralIso hx' (hν.framed.regular hc) L').hom

theorem stabilizerIso_matches :
    hν.MatchesStabilizers H H' hx hx' hc (hν.stabilizerIso hg H H' hx hx' hc) := by
  intro W V L L'
  rw [hν.stabilizerIso_comm hg H H' hx hx' hc L L', Iso.symm_self_id_assoc]
  exact (hν.onKostant hg H H').torusIso_matches H.charts H'.charts hc
    (hν.framed.regular hc) L L'

include hg in
theorem existsUnique_stabilizerIso :
    ∃! j, hν.MatchesStabilizers H H' hx hx' hc j := by
  refine ⟨_, hν.stabilizerIso_matches hg H H' hx hx' hc, ?_⟩
  intro j hj
  obtain ⟨L⟩ := cameralTorus k D.datum D.base hg f G _ A K.weyl g _ hc
  obtain ⟨L'⟩ := cameralTorus k d.H.datum d.H.base (d.positive.goodCharacteristic hg)
    f E.Q _ A' K'.weyl g c (hν.framed.regular hc)
  rw [hν.stabilizerIso_eq hg H H' hx hx' hc L L' _ (hj L L')]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

end TorsorDatum.IsTransfer
end Langlands.Ngo
