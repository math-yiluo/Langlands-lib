import Langlands.Endoscopy.CoTempered.PacketSeries
import Langlands.Endoscopy.CoTempered.StarBlockModel
import Langlands.Endoscopy.CoTempered.StarPacketFamily

/-! # The maximal packet operator at a marked occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
open Langlands.Endoscopy.Classification PairedExtension

universe u g r i o t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {R : J.Operators} {x : Key K} {p : B.Presentation x}
  {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {y : N.Occ}
  (m : StarMarked R S T N y) (paired : X.I.act.IntertwiningMap X.I.act)
  (op : HEq paired (R.blockOp p T.one T.j p.flipAll
    ((B.packet p.residual).toSupport y.1)).selfMap)
  {Y : LocalGroup.{g}} {τ : LocalGroup.Irr.{g,r} Y}
  (A : Model B p.residual X.ambient.group Y τ)

abbrev selected (T : StarKeyData X B p) := (B.packet p.residual).toSupport T.inducingOcc

/-- The two fields needed to identify the maximal column before making
any choice of sorted or intermediate parabolic. -/
structure Binary where
  binary : X.I.act.Equiv (A.inducing (selected T)).act
  packet : ∀ f, binary (paired f) = A.paired (selected T) (binary f)

include m op in
set_option maxHeartbeats 1600000 in
theorem marked (block : StarBlockModelStatement.{u,g,r,i,o,t,v,k,a})
    (h : IsBlockModel R p T.one T.j A) : Nonempty (Binary (T := T) paired A) := by
  obtain ⟨q, _, _⟩ := X.head
  let id := (Representation.Equiv.refl X.std.act).toIntertwiningMap
  let Z : StarMaps X := ⟨X.std, id, fun _ _ e => e, id, X.incl.comp q, paired⟩
  have hz : StarAt R p N y T Z := by
    have binary := m.models.binary
    rw [m.inducing] at binary
    obtain ⟨hs, he⟩ := binary
    exact ⟨m.inducing, m.ambient, hs, he, op⟩
  obtain ⟨_, _, j, hj⟩ := (block R p T Y τ).2 A h N y Z hz
  exact ⟨j, hj⟩

variable [NonarchimedeanGroup X.G] {U : OpenSubgroup X.G} (D : Parameters A.P U)
  (b : Binary (T := T) paired A)

/-- Move the actual marked induction into compact coordinates. -/
def Binary.image : X.I.act.Equiv ((maximal A D (selected T)).induced 0).act :=
  b.binary.trans (maximalCoordinates A D (selected T)).source.symm

set_option maxHeartbeats 1600000 in
theorem Binary.action (f : X.I.Sec) :
    let c := selected T
    let I := maximal A D c
    let w := maximalLift A D c
    let L := maximalCoordinates A D c
    b.image paired A D (paired f) =
      I.extension w L (A.op c) (I.normalized w L (A.op c) (b.image paired A D f)) := by
  apply (maximalCoordinates A D (selected T)).source.toLinearEquiv.injective
  refine Eq.trans ?_ (maximal_selfMap A D (selected T) (b.image paired A D f)).symm
  have h (v : X.I.Sec) :
      (maximalCoordinates A D (selected T)).source (b.image paired A D v) = b.binary v :=
    (maximalCoordinates A D (selected T)).source.toLinearEquiv.apply_symm_apply _
  exact (h (paired f)).trans ((b.packet f).trans
    (congrArg (A.paired (selected T)) (h f).symm))

end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
