import Langlands.Endoscopy.ECR.JordanRestriction
import Langlands.Endoscopy.ECR.CoTempered
import Langlands.Endoscopy.Packet.ComponentInclusion
import Langlands.Endoscopy.Packet.Branching

/-! # Pair removal and the inducing packet -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SignOccurrence
open Langlands.Endoscopy.Parameter Packet Packet.BlockProjection
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}
    {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S} {keep : Finset X.param.I}

/-- The smaller classical parameter retains all good blocks or deletes a
pair of identical good blocks. Its paired part is empty. -/
structure LeviDeletion (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S) (keep : Finset X.param.I) where
  param : Parameter.{u,v,w,i} C
  blocks : WeilDecomposition R param
  good : param.bad = 0
  f : param.I ↪ X.param.I
  covers : Finset.univ.map f = keep
  same : ∀ j, param.block j = X.param.block (f j)
  shape : keep = Finset.univ ∨ ∃ j k, j ≠ k ∧ X.param.block j = X.param.block k ∧
    keep = (Finset.univ.erase j).erase k

namespace LeviDeletion
variable (A : X.LeviDeletion keep)

theorem same_base (j : A.param.I) : (A.blocks.good j).base = X.base (A.f j) := by
  apply Multiset.singleton_inj.mp
  rw [base, ← (A.blocks.good j).baseSupport_eq, ← (X.blocks.good (A.f j)).baseSupport_eq,
    ← A.blocks.realizes, ← X.blocks.realizes]
  exact congrArg (fun b => baseSupport (R.realize b)) (A.same j)

theorem induces : BlockInclusion A.f X.param.family A.param.family := by
  have hi (j k : A.param.I) : X.param.family.iso.r (A.f j) (A.f k) ↔ A.param.family.iso.r j k := by
    change X.param.block (A.f j) = X.param.block (A.f k) ↔ A.param.block j = A.param.block k
    rw [A.same,A.same]
  rcases A.shape with h | ⟨j,k,hne,he,h⟩
  · exact BlockInclusion.of_full hi (A.covers.trans h)
  · exact BlockInclusion.of_pair hi (A.covers.trans h) hne he

theorem det (x : Packet.A A.param.I) : X.param.family.det (pad A.f x) = A.param.family.det x :=
  BlockInclusion.det_pad (fun j => congrArg C.dim (A.same j).symm) x

theorem sArthur : A.induces.inclusion (A.param.family.centralRelations.mkQ A.param.sArthur) =
    X.param.family.centralRelations.mkQ X.param.sArthur := by
  have hs : A.param.sArthur = project A.f X.param.sArthur := by
    rw [A.param.sArthur_eq, X.param.sArthur_eq]
    funext j
    simp only [project,LinearMap.coe_mk,AddHom.coe_mk,arthurElement,A.same]
  rw [hs]
  apply A.induces.inclusion_project
  intro j k h
  change X.param.block j = X.param.block k at h
  simp only [X.param.sArthur_eq, arthurElement, h]

end LeviDeletion

/-- Formal induction from a fixed general linear factor and a packet on the
smaller classical group. -/
structure LeviPacket (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S) (keep : Finset X.param.I) where
  deletion : X.LeviDeletion keep
  packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S deletion.param
  sign : S.Irr deletion.param.group → ℂ
  induce : S.Irr deletion.param.group → S.Irr X.param.group →₀ ℂ
  separated : Function.Injective packet.pairing
  ambient : X.old.MultiplicityFree
  identity : packet.Branching X.old deletion.induces.inclusion.toAddMonoidHom induce

namespace LeviPacket
variable (A : X.LeviPacket keep)

def member (z : A.packet.Occ) : SignOccurrence R S :=
  ⟨A.deletion.param, A.deletion.blocks, A.packet, z, A.sign⟩

/-- The ambient occurrence has nonzero coefficient in the induction. -/
def Occurs (z : A.packet.Occ) : Prop := A.induce (A.packet.label z) (X.old.label X.index) ≠ 0

theorem unique : ∃! z, A.Occurs z :=
  A.identity.unique_source A.separated A.ambient X.index

theorem occurs_iff (z : A.packet.Occ) : A.Occurs z ↔ ∀ b,
    X.old.pairing X.index (A.deletion.induces.inclusion b) = A.packet.pairing z b :=
  A.identity.occurs_iff A.separated A.ambient z X.index

theorem distinguished {z : A.packet.Occ} (h : A.Occurs z) :
    X.old.pairing X.index (X.param.family.centralRelations.mkQ X.param.sArthur) =
    A.packet.pairing z (A.deletion.param.family.centralRelations.mkQ A.deletion.param.sArthur) := by
  rw [← A.deletion.sArthur]
  exact (A.occurs_iff z).mp h _

theorem retains {z : A.packet.Occ} (h : A.Occurs z) : X.Retains (A.member z) keep X.length := by
  refine ⟨A.deletion.good,A.deletion.f,A.deletion.covers,fun j =>
    ⟨A.deletion.same_base j,congrArg C.arthurDim (A.deletion.same j),?_⟩⟩
  have he := (A.occurs_iff z).mp h (A.deletion.param.family.gen j)
  exact he.symm.trans (congrArg (X.old.pairing X.index) (A.deletion.induces.inclusion_gen j))

end LeviPacket
end Langlands.Endoscopy.ECR.SignOccurrence
