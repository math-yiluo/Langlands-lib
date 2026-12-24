import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.Classification.ProperTempered
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Tempered induction from an action with arbitrary general linear blocks -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.ProperInduction x)
    (P : ParabolicModel (B.group x).X (p.Levi R.linear))
    (M : B.ComponentAction x p.residual p.keep (p.ind R.linear P))

/-- A proper induction model with common tests. The data on constituents
concern the unmarked lists for the residual classes. -/
structure ActionInput : Prop where
  normalized : P.Normalized (B.group x)
  tests : R.MixedTests x M.value
  assign : ∀ d : M.Marking, d.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)
  free : ∀ c : p.Class, Function.Injective (M.label c.val)
  disjoint : ∀ c c' : p.Class, c.val ≠ c'.val → ∀ b b', M.label c.val b ≠ M.label c'.val b'
  preserve : p.PreservesComponent R.linear P
  bound : (B.group x).AbelianIndexTwo → x.G.degree ≤ 2

namespace ActionInput
variable {R p P M} (H : ActionInput R p P M)

include H in
theorem multiplicityFree (d : M.Marking) (res : (B.packet p.residual).MultiplicityFree) :
    (B.packet x).MultiplicityFree := by
  obtain ⟨e,labels,_⟩ := H.assign d
  intro j k eq
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨a',b'⟩,rfl⟩ := e.surjective k
  have same : M.label ((B.packet p.residual).label a) b = M.label ((B.packet p.residual).label a') b' :=
    (labels ⟨a,b⟩).symm.trans (eq.trans (labels ⟨a',b'⟩))
  have base : a = a' := by
    apply res
    by_contra hne
    exact H.disjoint ((B.packet p.residual).toSupport a) ((B.packet p.residual).toSupport a') hne b b' same
  subst a'
  have slot : b = b' := H.free ((B.packet p.residual).toSupport a) same
  subst b'
  rfl

include H in
/-- Keep the splittings indexed by class and the new characters indexed by
occurrence. Agreement with the table then gives realized counts. -/
theorem realization (d : M.Marking) (restricts : d.Restricts) :
    ∃ N, p.Realizes R.linear P N := by
  apply (p.realizes_iff R.linear P).mpr
  let dec : p.Decomposition R.linear P :=
    { summand := M.summand
      label := M.label
      splitting := M.splitting
      character := fun j b => d.character ⟨j,b⟩
      restricts := fun j b s => restricts ⟨j,b⟩ s }
  exact ⟨dec,H.assign d⟩

include H in
theorem relations (mark : ComponentInductionStatement.{u,v,w,i,g,r,o,max g r})
    (general : GeneralStepStatement.{u,v,w,i,g,r,o,a}) (hp : B.Presents x)
    (res : (B.packet p.residual).MultiplicityFree) :
    B.Paired x ∧ D.ECR1 x ∧ D.ECR2 x ∧ R.ALIR x ∧ (B.packet x).MultiplicityFree ∧
      B.EvenAction x ∧ ∃ N, p.Realizes R.linear P N := by
  obtain ⟨⟨d⟩,data⟩ := mark M
  obtain ⟨restricts,_,identifies⟩ := data d
  have he := (identifies (B.packet x)).mpr (H.assign d)
  obtain ⟨a,b,c,even,_⟩ := general.1 R x M.value H.tests (fun s f => (he s f).symm)
  exact ⟨⟨hp, fun j s => GoodFamily.addChar_sign ((B.packet x).pairing j) _⟩,a,b,c,
    H.multiplicityFree d res,even,H.realization d restricts⟩

end ActionInput

/-- The marked component action supplies a proper presentation of the packet
and its tempered stage, even for blocks outside the self-dual range. -/
theorem componentStageOfAction (mark : ComponentInductionStatement.{u,v,w,i,g,r,o,max g r})
    (general : GeneralStepStatement.{u,v,w,i,g,r,o,a})
    {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {C : Comparisons W} {G : Index (Quadratic W)}
    {φ : G.Param} (below : (L.componentClaims C).Below G) (ht : G.Tempered φ)
    {q : (L.table G.extension).ProperInduction (G.key φ)}
    {Q : ParabolicModel ((L.table G.extension).group (G.key φ)).X (q.Levi (L.ops G.extension).linear)}
    {A : (L.table G.extension).ComponentAction (G.key φ) q.residual q.keep
      (q.ind (L.ops G.extension).linear Q)} (H : ActionInput (L.ops G.extension) q Q A) :
    L.Relations G φ ∧ ((L.table G.extension).packet (G.key φ)).MultiplicityFree ∧
      (L.table G.extension).ComponentTemperedMembers (G.key φ) ∧
      (L.table G.extension).TemperedMembers (G.key φ) ∧
      (L.table G.extension).EvenAction (G.key φ) ∧ (L.ops G.extension).NormalizedInduction (G.key φ) := by
  have hp := L.presents G.extension (G.key φ)
  have small := (q.tempered_factors hp (L.presents _ _) ht).1
  have hf := (L.component_smaller below q.residual q.smaller small).2.1
  obtain ⟨paired,princ,endoscopic,alir,free,even,⟨N,real⟩⟩ := H.relations mark general hp hf
  obtain ⟨dec,assigned⟩ := (q.realizes_iff (L.ops G.extension).linear Q).mp ⟨N,real⟩
  have temp := L.proper_tempered below ht q (L.ops G.extension).linear Q H.preserve real
  exact ⟨⟨⟨paired,princ,endoscopic⟩,alir⟩,free,
    ((L.table G.extension).componentMembers_iff_of_not_abelianIndexTwo _
      (q.not_abelian_index_two H.bound)).mpr temp,temp,even,q,Q,H.normalized,dec,assigned⟩

end Langlands.Endoscopy.Tempered
