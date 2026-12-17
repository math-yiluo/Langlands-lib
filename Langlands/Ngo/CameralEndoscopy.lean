import Langlands.Ngo.CameralTwistedTransfer
import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.Endoscopy.TwistedTransfer
import Langlands.Ngo.Endoscopy.TransferProof

/-! # Cameral transfer for an endoscopic reduction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
universe u v w t z

namespace Langlands.Ngo

variable {D : BasedDatum.{v,u,w}} {κ : DualTorus D} {b : (kappaRootDatum D κ).Base}
  {k : Type u} [Field k]

/-- Each positive endoscopic root has at least its endoscopic height
when considered in the ambient positive system. -/
theorem IsKappaBase.height_le (hb : IsKappaBase D κ b) {i : KappaRoot D κ} (hi : b.IsPos i) :
    b.height i ≤ D.base.height i.val := by
  have hs (j : KappaRoot D κ) (hj : j ∈ b.support) : b.height j ≤ D.base.height j.val := by
    rw [b.height_one_of_mem_support hj]
    exact Int.add_one_le_of_lt ((hb j).1.mp (b.isPos_of_mem_support hj))
  apply hi.induction_on_add hs
  intro i j l he ih hj
  have he' : D.datum.root l.val = D.datum.root i.val + D.datum.root j.val := he
  rw [b.height_add he, D.base.height_add he']
  exact add_le_add ih (hs j hj)

theorem IsKappaBase.coxeterBound_le (hb : IsKappaBase D κ b) :
    coxeterBound b ≤ coxeterBound D.base := by
  let := Fintype.ofFinite D.I
  let := Fintype.ofFinite (KappaRoot D κ)
  unfold coxeterBound
  apply Finset.sup_le
  intro i _
  by_cases hi : b.IsPos i
  · refine le_trans ?_ (Finset.le_sup (f := fun j => (D.base.height j + 1).toNat)
      (Finset.mem_univ i.val))
    exact Int.toNat_le_toNat (add_le_add_left (hb.height_le hi) _)
  · rw [b.isPos_iff'] at hi
    change (b.height i + 1).toNat ≤ _
    omega

theorem IsKappaBase.goodCharacteristic (hb : IsKappaBase D κ b) (hg : GoodCharacteristic k D.base) :
    GoodCharacteristic k b :=
  hg.imp_right (fun hp => lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb.coxeterBound_le) hp)

namespace TorsorDatum

variable {S : Scheme.{u}} {f : S ⟶ Spec (.of k)}
  {G : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
  {d : TorsorDatum D G} {E : d.Associated}
  {A : ToralTwist f G (basedAutomorphisms D.datum D.base).subtype}
  {B : ToralTwist f E.Q (basedAutomorphisms d.H.datum d.H.base).subtype}
  {ν : B.base.bundle ⟶ A.base.bundle}

/-- The action of the ambient label includes the Weyl correction of the
component group lift. -/
theorem IsTransfer.framed (hν : d.IsTransfer E A B ν) :
    Cameral.IsFramedTransfer (kappaRootSubdatum D d.κ) A B d.overG E.overH ν := by
  refine ⟨fun s x => hν s x, ?_⟩
  intro q
  let z : EndoscopicExtension D d.κ d.b (MonoidHom.id _) := ⟨q.left, q.right⟩
  let g := kappaTransfer D d.κ d.b (MonoidHom.id _) z
  exact ⟨⟨g.left, g.right⟩, rfl, (kappaTransfer_lattices D d.κ d.b (MonoidHom.id _) z).1.symm⟩

/-- Specialization to group schemes representing the two root subfunctors. -/
theorem IsTransfer.onRootGroups (hν : d.IsTransfer E A B ν)
    (h : CameralTwistedTransferStatement.{u,v,v,w,max v u w}) (hg : GoodCharacteristic k D.base)
    {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
    {e : Cameral.Evaluation A M} {e' : Cameral.Evaluation B N}
    (he : e.IsRoot) (he' : e'.IsRoot) : Cameral.HasTransfer hν.framed e e' :=
  h k (kappaRootSubdatum D d.κ) D.base d.b hg (d.positive.goodCharacteristic hg)
    hν.framed e e' (.inr ⟨he, he'⟩)

/-- Transfer on groups equipped with comparisons to the root models,
in particular on the stabilizers of the twisted Kostant sections. -/
theorem IsTransfer.onCentralizers (hν : d.IsTransfer E A B ν)
    (h : CameralTwistedTransferStatement.{u,v,v,w,max v u w}) (hg : GoodCharacteristic k D.base)
    {F : Cameral.TwistedFixed A} {F' : Cameral.TwistedFixed B}
    (R : Cameral.TwistedRoot F) (R' : Cameral.TwistedRoot F')
    {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
    (i : M ≅ R.group.toGrp) (i' : N ≅ R'.group.toGrp) :
    Cameral.HasTransfer hν.framed (R.evaluation i) (R'.evaluation i') :=
  hν.onRootGroups h hg (R.evaluation_isRoot i) (R'.evaluation_isRoot i')

end TorsorDatum

namespace Cameral.HasTransfer

variable {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ η ν}
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  {e : Evaluation A M} {e' : Evaluation B N} (r : HasTransfer l e e')

/-- The unique homomorphism with the prescribed frame evaluations. -/
def hom (r : HasTransfer l e e') : (baseChange ν.left).obj M ⟶ N :=
  r.choose

theorem matchesTransfer : MatchesTransfer l e e' r.hom := r.choose_spec.1

theorem unique (n : (baseChange ν.left).obj M ⟶ N) (hn : MatchesTransfer l e e' n) :
    n = r.hom := r.choose_spec.2.1 n hn

variable {Z : Scheme.{u}} (c : Z ⟶ B.base.bundle.left)

theorem isIso (hc : (c ≫ ν.left) ⁻¹ᵁ A.regular = ⊤) :
    IsIso ((baseChange c).map r.hom) := r.choose_spec.2.2 c hc

/-- Transfer between the two group schemes over the parameter scheme. -/
def atParameter (r : HasTransfer l e e') (c : Z ⟶ B.base.bundle.left) :
    (baseChange (c ≫ ν.left)).obj M ⟶ (baseChange c).obj N :=
  (baseChangeCompIso ν.left c M).hom ≫ (baseChange c).map r.hom

theorem atParameter_isIso (hc : (c ≫ ν.left) ⁻¹ᵁ A.regular = ⊤) :
    IsIso (r.atParameter c) :=
  IsIso.comp_isIso' (baseChangeCompIso ν.left c M).isIso_hom (r.isIso c hc)

end Cameral.HasTransfer
end Langlands.Ngo
