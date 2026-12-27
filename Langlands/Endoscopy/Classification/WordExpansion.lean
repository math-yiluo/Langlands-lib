import Langlands.Endoscopy.Classification.SupportedDescent
import Langlands.Endoscopy.Classification.IdentityExpansion

/-! # The unit word and the finite length of parabolic induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ} {p : B.Presentation x}

/-- The sum over residual occurrences on the identity component, without
signs or component indices. -/
def UnitExpansion (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ f : (B.group x).IdentityTest,
    (∑ j : (B.packet p.residual).Occ,
      let c := (B.packet p.residual).toSupport j
      Character.distribution (B.group x).haar (R.ind p c) (R.adm p c) f.val) =
    ∑ j, (B.group x).theta ((B.packet x).label j) f.val

private theorem of_occurrences (H : LocalGroup.{g}) {I J : Type o} [Fintype I] [Fintype J]
    {C : Type*} (q : I → C) (hq : Function.Surjective q)
    {V : C → Type r} [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    (ρ : ∀ c, Representation ℂ H.X (V c)) (ha : ∀ c, IsAdmissible (ρ c))
    (label : J → H.Irr.{g,r})
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2)
    (he : ∀ f : H.IdentityTest,
      (∑ i, Character.distribution H.haar (ρ (q i)) (ha (q i)) f.val) =
      ∑ j, H.theta (label j) f.val) :
    (∀ c, IsFiniteLength (MonoidAlgebra ℂ H.X) (ρ c).asModule) ∧
    ((∀ c, IsUnitarizable (ρ c)) → ∀ j, H.Unitary (label j)) := by
  let A := fun i => SmoothRep.of (ρ (q i)) (ha (q i)).1
  have e : H.IdentityExpansion A (fun i => ha (q i)) label := he
  refine ⟨fun c => ?_, fun hu => e.unitary hi (fun i => hu (q i))⟩
  obtain ⟨i,rfl⟩ := hq c
  exact e.length hi i

private theorem index_one_or_two (B : PacketTable.{u,v,w,i,g,max g r,o} K)
    (hp : 0 < x.G.degree) :
    (B.group x).identity.toSubgroup.index = 1 ∨ (B.group x).identity.toSubgroup.index = 2 := by
  have e := B.components (B.P x).group (by rw [B.group_eq]; exact hp)
  rw [e]
  cases B.C.kind (B.P x).group <;> simp [ECR.Kind.index]

private theorem covers (p : B.Presentation x) :
    Function.Surjective (B.packet p.residual).toSupport := by
  intro c
  obtain ⟨j,hj⟩ := c.property
  exact ⟨j,Subtype.ext hj⟩

theorem UnitExpansion.finite_and_unitary (e : R.UnitExpansion p) (hp : 0 < x.G.degree) :
    (∀ c : p.Class, IsFiniteLength (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule) ∧
    ((∀ c : p.Class, IsUnitarizable (R.ind p c)) → B.UnitaryMembers x) :=
  of_occurrences (B.group x) (B.packet p.residual).toSupport (covers p)
    (V := R.Space p) (R.ind p) (R.adm p) (B.packet x).label (index_one_or_two B hp) e

namespace WordComparisons
variable (T : R.WordComparisons x F) (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (H : R.WholeModel x) (d : R.ActionLaws p)
include T hd H d

/-- At the unit, the comparison on the identity component is an unsigned
expansion in the characters of the target labels. -/
theorem expansion : R.UnitExpansion p := by
  intro f
  obtain ⟨z,hz⟩ := p.word_surjective 1
  have he := T.kernel_value (central_det_evenO hd) p z (by rw [hz,map_one]) f.val f.property
  rw [H.value] at he
  have eq (c : p.Class) : (R.selfMap p z c).toLinearMap = 1 := by
    rw [R.selfMap_eq_pairedOp, hz]
    exact pairedOp_one (d.unit c) (d.extension c)
  have nz : (↑(B.C.kind (B.P x).group).index : ℂ) ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  unfold value at he
  simp_rw [eq,BaseChange.twistedDistribution_one] at he
  have e := congrFun (B.index_smul_arthurTrace x) f
  rw [Pi.smul_apply, smul_eq_mul, arthurTrace, ← he, mul_inv_cancel_left₀ nz] at e
  exact e

/-- Once semisimplicity holds, the finite lists with projections follow. -/
theorem lists (hp : 0 < x.G.degree)
    (hs : ∀ c : p.Class, (R.ind p c).IsSemisimpleRepresentation) : Nonempty (R.Lists p) := by
  have hf := ((T.expansion hd H d).finite_and_unitary hp).1
  have : ∀ c : p.Class, IsNoetherian (MonoidAlgebra ℂ (B.group x).X) (R.ind p c).asModule :=
    fun c => (isFiniteLength_iff_isNoetherian_isArtinian.mp (hf c)).1
  choose L hl using fun c : p.Class => (B.group x).constituents_of_semisimple
    (R.ind p c) (R.adm p c) inferInstance (hs c)
  let empty : LocalGroup.ConstituentList.{g,max g r} (B.group x) := ⟨0,Fin.elim0⟩
  let U := Function.extend (fun c : p.Class => c.val) L (fun _ => empty)
  have hu (c : p.Class) : U c.val = L c :=
    Subtype.val_injective.extend_apply L (fun _ => empty) c
  have hU (c : p.Class) : (U c.val).Splits (R.ind p c) := by rw [hu]; exact hl c
  exact ⟨{
    summand := fun a => ULift.{o} (Fin (U a).length)
    label := fun a j => (U a).label j.down
    splitting := fun c => (hU c).lift.some }⟩

/-- An invariant positive form on each induction gives both the splitting
and unitarity of all target packet members. -/
theorem lists_of_unitary (hp : 0 < x.G.degree) (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c)) :
    Nonempty (R.Lists p) ∧ B.UnitaryMembers x := by
  have h := (T.expansion hd H d).finite_and_unitary hp
  refine ⟨T.lists hd H d hp (fun c => ?_),h.2 (fun c => hu c)⟩
  exact admissibleUnitarySemisimplicity (B.group x).X
    (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal _) _ _ (R.adm p c) (hu c)

end WordComparisons
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
