import Langlands.Endoscopy.CoTempered.MixedComponentComparisonRows

/-! # Comparing the two inner presentations under component temperedness -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Parameter Parameter.LocalKind MixedScalar MixedReplacement MixedPlane
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ m
set_option maxHeartbeats 5500000

namespace MixedPlane
private theorem kind_eq {Q : Type*} {G H : Index Q} (same : G.SameFamily H) :
    G.kind = H.kind := by cases G <;> cases H <;> first | rfl | contradiction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {Λ : Type l} {W : Type w} [DecidableEq W]
variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} (A : Coordinates L c C)
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    {j : Fin P.q.t} (D : InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))

private theorem temperedAt {G : Index (Quadratic V)} (temp : L.ComponentTemperedInput G)
    (x : Key K) (hi : x.G.degree ≤ G.degree) (ht : x.G.Tempered x.ψ)
    (reg : ¬ ((L.table K).group x).AbelianIndexTwo) : (L.table K).TemperedMembers x := by
  apply ((L.table K).componentMembers_iff_of_not_abelianIndexTwo x reg).mp
  obtain ⟨H,eq,ψ⟩ := x
  subst K
  exact (((L.table H.extension).componentSubset_iff _).mp (temp H hi ψ ht).2).2

variable {A P D}

/-- Use the component form of the tempered hypothesis on the two diagonal
parameters and the smaller packet hypothesis at all three presentations. -/
private theorem ComponentOrdinaryRows.mixed
    (rows : ComponentOrdinaryRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P D)
    (lift : MixedComponentLiftFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁})
    (lem : MixedLift.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul})
    (lemC : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁})
    (hc : C.CaseC) (packet : L.PacketInput c.key.G) (temp : L.ComponentTemperedInput c.key.G)
    (range : StandardRange (L.table K)) (cat : BlockTraceCatalog (L.table K))
    (binary : BinaryTempered V) (bound : BinaryBound (L.table K)) (norm : PacketCoordinates.Normalized (L.ops K) P.p) :
    StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  obtain ⟨⟨N,real⟩,⟨H,dual⟩⟩ := counts P packet
  have yLt : P.y.G.degree < c.key.G.degree := by rw [P.group]; exact P.smaller
  have innerLt : D.z.G.degree < c.key.G.degree := by
    obtain ⟨m,eq⟩ := D.change.degree
    exact lt_of_le_of_lt (by rw [eq]; exact Nat.le_add_right _ _) yLt
  have compat (x : Key K) (lt : x.G.degree < c.key.G.degree) : (L.ops K).Compatible x := by
    obtain ⟨G,h,ψ⟩ := x
    subst K
    exact (packet.2 G lt ψ).2.1
  obtain ⟨Z,inner⟩ := compat D.z innerLt D.p
  obtain ⟨existence,R,data⟩ := rows N H Z real dual inner
  have mid : P.q.residual.G.degree ≤ P.y.G.degree := by rw [P.q.balance]; omega
  have reg := notBinary P range (L.presents K _) binary bound
  have td := temperedAt temp R.d (by rw [R.groupD]; exact mid.trans yLt.le) R.diagD
    (reg _ (by rw [R.groupD]) (by rw [R.groupD]))
  have te := temperedAt temp R.e (by rw [R.groupE]; exact yLt.le) R.diagE
    (reg _ (by rw [R.groupE]; exact kind_eq P.q.same) (by rw [R.groupE]; exact mid))
  have inputs := data (finiteAction norm) td te
  obtain ⟨Y⟩ := lift lem L c C hc packet range cat P N (fun _ _ => rfl) real existence A.b A.size
    (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)
    A.H A.hm A.hr A.traces (A.catalog P) norm (R.models inner dual (finiteAction norm) td te)
    R.I R.outside inputs.1 inputs.2
  have mixed := (starPacketC lemC L c C hc packet Y).2
  exact ⟨mixed,mixed.equation⟩

end MixedPlane

theorem mixedComponentComparisonRows :
    MixedComponentComparisonRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,m} := by
  intro W _ Λ S p _ F e L K ok c C keys present lift lem lemC step parameter table split binary bound point
    Y _ _ ρ M coord tensor ss det hc packet temp A rows
  have range := (tensor M coord ss det (L.presents K)).1
  have cat := (starCatalog coord M.toBlockModels M.compatible).1
  have bt := binaryTempered F e parameter
  obtain ⟨P⟩ := keys c C hc range A.names id rfl rfl (fun _ _ => rfl)
  let j : Fin P.q.t := ⟨0,by rw [P.one']; decide⟩
  rcases innerAlternative P range present hc (fun _ _ => rfl) j with
    ⟨⟨D⟩⟩ | ⟨D,base,plane,dim,hb,hd,ht,empty⟩
  · exact ((rows P).ordinary j D).mixed lift lem lemC hc packet temp range cat bt bound (rows P).norm
  · have E : Conditions P D :=
      ⟨base,dim,range,LineParity.of_tensor M,split,bt,bound,point,temp,(rows P).norm⟩
    have mid : P.q.residual.G.degree ≤ P.y.G.degree := by rw [P.q.balance]; omega
    have small : P.y.G.degree ≤ c.key.G.degree := by rw [P.group]; exact P.smaller.le
    have le := (mixedDegree P).1.trans (mid.trans small)
    obtain ⟨weight⟩ := D.weight binary parameter table temp le base dim (D.goodLine (P := P) range dim E.good)
    exact (E.mixedComponent step hd hc packet cat
      ((rows P).plane hb hd ht empty j D plane E weight)).2

end Langlands.Endoscopy.CoTempered
