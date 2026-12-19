import Langlands.Ngo.CameralFixedInclusion
import Langlands.Ngo.CameralPinnedTransfer
import Langlands.Ngo.PinnedCentralizer
import Langlands.Ngo.Endoscopy.TwistedTransferProof

/-! # Simultaneous pinned and cameral descriptions of the regular centralizer -/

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

/-- A cameral realization of the specified pinned centralizer with unique
normalized comparison to the root subgroup of the fixed group. -/
structure PinnedKostant.CameralModel where
  fixed : Cameral.TwistedFixed A
  root : Cameral.TwistedRoot fixed
  iso : C.J.toGrp ≅ root.group.toGrp
  normalized : K.pair.IsCameralEvaluation (root.evaluation iso)
  unique : ∀ i : C.J.toGrp ≅ root.group.toGrp,
    K.pair.IsCameralEvaluation (root.evaluation i) → i = iso
  regular : K.pair.regularSemisimple ≤ K.pair.regular
  charts : (root.evaluation iso).Regular

variable {K C} (M : K.CameralModel C)

namespace PinnedKostant.CameralModel

/-- The comparison with the universal stabilizer is the one used for
the gerbe and the dilation action. -/
def data : K.CameralData where
  comparison := C.comparison
  extension := C.extension
  regular := M.regular
  evaluation := M.root.evaluation M.iso
  normalized := M.normalized
  root := M.root.evaluation_isRoot M.iso
  charts := M.charts

theorem data_comparison : M.data.comparison = C.comparison := rfl

/-- The open comparison from the pinned centralizer to the fixed group. -/
def toFixed : C.J.toGrp ⟶ M.fixed.group.toGrp := M.root.toFixed M.iso

theorem openImmersion : IsOpenImmersion M.toFixed.hom.hom.left := M.root.toFixed_open M.iso

theorem identifiesNeutral : Cameral.IdentifiesNeutral M.toFixed := M.root.toFixed_neutral M.iso

theorem isIso (hg : GoodCharacteristic k D.base)
    {Z : Scheme.{u}} {g : Z ⟶ S} (c : Over.mk g ⟶ A.base.bundle)
    (hc : c.left ⁻¹ᵁ A.regular = ⊤) : IsIso ((baseChange c.left).map M.toFixed) :=
  M.root.toFixed_isIso M.iso hg c hc

end PinnedKostant.CameralModel

namespace TorsorDatum

variable {d : TorsorDatum D G} {E : d.Associated}
    {A' : ToralTwist f E.Q (basedAutomorphisms d.H.datum d.H.base).subtype}
    {B' : PinnedForm d.H f E.Q}
    {χ' : vectorScheme (splitGroup d.H k) ⟶ toralBase k (splitPinning d.H k).rootDatum}
    {ε' : toralBase k (splitPinning d.H k).rootDatum ⟶ vectorScheme (splitGroup d.H k)}
    {q' : (baseChange χ'.left).obj (regularCentralizer (adjointAction (splitGroup d.H k)) ε') ⟶
      universalCentralizer (adjointAction (splitGroup d.H k))}
    {K' : PinnedKostant d.H χ' ε' A' B'}
    {C' : K'.pair.Centralizer (β := (splitOuterEquiv d.H k).toMonoidHom) q'}
    (M' : K'.CameralModel C')
    {ν : A'.base.bundle ⟶ A.base.bundle} (hν : d.IsTransfer E A A' ν)
    (hg : GoodCharacteristic k D.base)

include hg in
theorem IsTransfer.onFixed : Cameral.HasTransfer hν.framed M.fixed.evaluation M'.fixed.evaluation :=
  cameralTwistedTransfer k _ D.base d.b hg (d.positive.goodCharacteristic hg) hν.framed
    _ _ (.inl ⟨M.fixed.fixed, M'.fixed.fixed⟩)

/-- The morphism of regular centralizers over the whole endoscopic base. -/
def IsTransfer.mu : (baseChange ν.left).obj C.J.toGrp ⟶ C'.J.toGrp :=
  (hν.onKostant hg M.data M'.data).hom

theorem IsTransfer.mu_toFixed :
    hν.mu M M' hg ≫ M'.toFixed =
      (baseChange ν.left).map M.toFixed ≫ (hν.onFixed M M' hg).hom :=
  (M.root.toFixed_transfer M.iso M'.root M'.iso
    (hν.onKostant hg M.data M'.data) (hν.onFixed M M' hg)).symm

theorem IsTransfer.mu_isIso {Z : Scheme.{u}} (c : Z ⟶ A'.base.bundle.left)
    (hc : (c ≫ ν.left) ⁻¹ᵁ A.regular = ⊤) :
    IsIso ((baseChange c).map (hν.mu M M' hg)) :=
  (hν.onKostant hg M.data M'.data).isIso c hc

theorem IsTransfer.mu_unique (m : (baseChange ν.left).obj C.J.toGrp ⟶ C'.J.toGrp)
    (hm : m ≫ M'.toFixed = (baseChange ν.left).map M.toFixed ≫ (hν.onFixed M M' hg).hom) :
    m = hν.mu M M' hg := by
  have := M'.openImmersion
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_mono M'.toFixed.hom.hom.left).mp
  exact congrArg (fun x => x.hom.hom.left) (hm.trans (hν.mu_toFixed M M' hg).symm)

include hg in
theorem exists_unique_transfer :
    ∃! ν : A'.base.bundle ⟶ A.base.bundle, ∃ hν : d.IsTransfer E A A' ν,
      IsFinite ν.left ∧ ∃! m : (baseChange ν.left).obj C.J.toGrp ⟶ C'.J.toGrp,
        m ≫ M'.toFixed = (baseChange ν.left).map M.toFixed ≫ (hν.onFixed M M' hg).hom ∧
        ∀ {Z : Scheme.{u}} (c : Z ⟶ A'.base.bundle.left),
          (c ≫ ν.left) ⁻¹ᵁ A.regular = ⊤ → IsIso ((baseChange c).map m) := by
  obtain ⟨⟨ν, h, hu⟩, fin⟩ := twistedTransfer d E A A'
  exact ⟨ν, ⟨h, fin ν h, h.mu M M' hg, ⟨h.mu_toFixed M M' hg, fun c => h.mu_isIso M M' hg c⟩,
    fun m hm => h.mu_unique M M' hg m hm.1⟩, fun n hn => hu n hn.choose⟩

end TorsorDatum

/-- Uniform simultaneous realization of the pinned Kostant section,
regular centralizer and its normalized cameral description. -/
def PinnedCameralStatement : Prop :=
  ∀ (k : Type u) [Field k] (D : BasedDatum.{u,u,u}), GoodCharacteristic k D.base →
    ∃ (χ : vectorScheme (splitGroup D k) ⟶ toralBase k (splitPinning D k).rootDatum)
      (ε : toralBase k (splitPinning D k).rootDatum ⟶ vectorScheme (splitGroup D k))
      (q : (baseChange χ.left).obj (regularCentralizer (adjointAction (splitGroup D k)) ε) ⟶
        universalCentralizer (adjointAction (splitGroup D k))),
      IsCharacteristicMap (splitPinning D k) χ ∧ IsKostantSection (splitPinning D k) χ ε ∧
      IsSectionExtension (adjointAction (splitGroup D k)) χ ε
        (lieRegular (splitPinning D k) (adjointAction (splitGroup D k))) q ∧
      ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
        (ρ : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)),
        Nonempty (ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype) ∧
        Nonempty (PinnedForm D f ρ) ∧
        ∀ (A : ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype) (B : PinnedForm D f ρ),
          Nonempty (PinnedKostant D χ ε A B) ∧
          ∀ K : PinnedKostant D χ ε A B,
            Nonempty (K.pair.Centralizer (β := (splitOuterEquiv D k).toMonoidHom) q) ∧
            ∀ C : K.pair.Centralizer (β := (splitOuterEquiv D k).toMonoidHom) q,
              Nonempty (K.CameralModel C)

end Langlands.Ngo
