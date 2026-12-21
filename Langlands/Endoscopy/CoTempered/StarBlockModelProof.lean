import Langlands.Endoscopy.CoTempered.StarBlockModel
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PairedExtension

universe u g r i o t v k a

namespace IsBlockModel
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (one : p.t = 1) (j : Fin p.t)

private theorem tensor (c : p.Class) : IsAdmissible (R.blockRep p j c) ∧
    (R.blockRep p j c).IsIrreducible := by
  let τ := R.linear.rep (p.gl j)
  have ht := admissibleExternalTensor _ _ _ _ ((R.blockGroup p j).model τ).representation
    ((B.group p.residual).model c.val).representation τ.property c.val.property
  exact ⟨ht.1, ht.2 τ.val.exists_eq.choose_spec.1 c.val.val.exists_eq.choose_spec.1⟩

set_option maxHeartbeats 1000000 in
private theorem build (G Y : LocalGroup.{g}) (τ : LocalGroup.Irr.{g,r} Y)
    (cy : SecondCountableTopology Y.X) (cr : SecondCountableTopology (B.group p.residual).X)
    (hg : G = B.group x) (hy : R.blockGroup p j = Y)
    (ht : HEq (R.linear.rep (p.gl j)) τ) :
    ∃ A : Model B p.residual G Y τ, IsBlockModel R p one j A := by
  subst G Y
  cases eq_of_heq ht
  let A : Model B p.residual (B.group x) (R.blockGroup p j) (R.linear.rep (p.gl j)) :=
    { countGL := cy
      countRes := cr
      P := R.blockModel p one j
      w := (R.lift p p.flipAll.toWeyl).reindex (R.blockLevi p one j)
      adm := fun c => (tensor R p j c).1
      simple := fun c => (tensor R p j c).2
      op := R.blockOp p one j p.flipAll }
  exact ⟨A, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩

set_option maxHeartbeats 1200000 in
private theorem same {G Y : LocalGroup.{g}} {τ : LocalGroup.Irr.{g,r} Y}
    (A : Model B p.residual G Y τ) (h : IsBlockModel R p one j A) (c : p.Class)
    (s : IsSmooth (R.blockRep p j c)) :
    HEq (A.inducing c) (ind (R.blockModel p one j) (R.blockRep p j c) s) ∧
    HEq (A.paired c) (R.blockOp p one j p.flipAll c).selfMap := by
  obtain ⟨hg, hy, ht, hp, hw, ho⟩ := h
  subst G Y
  cases eq_of_heq ht
  obtain ⟨P, w, ha, hi, op⟩ := A
  dsimp only at hp hw ho
  have ep := eq_of_heq hp
  subst P
  have ew := eq_of_heq hw
  subst w
  refine ⟨HEq.rfl, ?_⟩
  change HEq (op c).selfMap _
  rw [eq_of_heq (ho c)]

private theorem chart {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {I J : Inducing.{g,r} G} {F : I.act.IntertwiningMap I.act}
    {H : J.act.IntertwiningMap J.act} (e : I = J) (h : HEq F H) :
    ∃ j : I.act.Equiv J.act, ∀ f, j (F f) = H (j f) := by
  subst J
  cases eq_of_heq h
  exact ⟨Representation.Equiv.refl _, fun _ => rfl⟩

end IsBlockModel

set_option maxHeartbeats 1000000 in
theorem starBlockModel : StarBlockModelStatement.{u,g,r,i,o,t,v,k,a} := by
  intro V _ _ K B D R x p X T Y τ
  constructor
  · intro cy cr hy ht
    exact IsBlockModel.build R p T.one T.j X.ambient.group Y τ cy cr
      (congrArg StarMember.group T.ambient) hy ht
  intro A h N y M ha
  let c := (B.packet p.residual).toSupport y.1
  have eqs := IsBlockModel.same R p T.one T.j A h c ha.smooth
  have ei := eq_of_heq (ha.induction.trans eqs.1.symm)
  have eo := ha.paired.trans eqs.2.symm
  rw [ha.inducing]
  exact ⟨ei, eo, IsBlockModel.chart ei eo⟩

end Langlands.Endoscopy.CoTempered
