import Langlands.Endoscopy.CoTempered.MixedComponentScalarFamily
import Langlands.Endoscopy.CoTempered.MixedComponentLiftFamilyProof
import Langlands.Endoscopy.CoTempered.MixedKeysProof
import Langlands.Endoscopy.CoTempered.StarPacketCProof
import Langlands.Endoscopy.CoTempered.StarMixedActionProof
import Langlands.Endoscopy.Classification.MultiplicativeActionProof

/-! # Proof of the scalar equation for a mixed chain -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard MainDiagram
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁

private theorem sameKind {Q : Type*} {G H : Index Q} (same : G.SameFamily H) :
    G.kind = H.kind := by cases G <;> cases H <;> first | rfl | contradiction

/-- A tempered parameter of degree at most that of `G` has tempered members once the
identity component of its group is not abelian of index two. -/
private theorem diagonalMembers {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {G : Index (Quadratic V)}
    (input : L.ComponentTemperedInput G)
    {K : Option (Quadratic V)} (x : Key K) (bound : x.G.degree ≤ G.degree)
    (diag : x.G.Tempered x.ψ) (reg : ¬ ((L.table K).group x).AbelianIndexTwo) :
    (L.table K).TemperedMembers x := by
  apply ((L.table K).componentMembers_iff_of_not_abelianIndexTwo x reg).mp
  obtain ⟨H,eq,ψ⟩ := x
  subst K
  exact (((L.table H.extension).componentSubset_iff _).mp (input H bound ψ diag).2).2

set_option maxHeartbeats 6000000 in
/-- The mixed branch supplies the induction lift and the original scalar equation. -/
theorem mixedComponentScalarFamily :
    MixedComponentScalarFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} := by
  intro lem lemC V grp top L K Λ S W inst ok c C hc packet tempered binary binaryBound range cat models
  obtain ⟨A,supply⟩ := models
  obtain ⟨P⟩ := mixedKeys c C hc range A.names id rfl rfl (fun _ _ => rfl)
  have alir : ∀ z : Key K, z.G.degree ≤ P.x.G.degree → (L.ops K).ALIR z := by
    intro z le
    cases z with
    | mk G eq ψ =>
      subst K
      exact (packet.2 G (le.trans_lt P.smaller) ψ).2
  obtain ⟨N,real⟩ := (alir P.x le_rfl).1 P.p
  have bound : P.y.G.degree ≤ P.x.G.degree := by rw [P.group]
  obtain ⟨H,dual⟩ := (alir P.y bound).1 P.q
  obtain ⟨existence,norm,z,p,leZ,rows⟩ := supply P N H real dual
  obtain ⟨Z,inner⟩ := (alir z leZ).1 p
  obtain ⟨R,data⟩ := rows Z inner
  have order : MixedFiniteAction (L.ops K) P.p :=
    ⟨P.p.Normalizer,inferInstance,inferInstance,P.p.word,fun t =>
      PacketTable.Transfers.Operators.multiplicativeAction (L.ops K) P.p t
        (norm t).1 (norm t).2.1 (norm t).2.2⟩
  have yLe := (bound.trans_lt P.smaller).le
  have reg := MixedPlane.notBinary P range (L.presents K _) binary binaryBound
  have td := diagonalMembers L tempered R.d (by rw [R.groupD]; exact (residualBound P.q).trans yLe)
    R.diagD (reg _ (by rw [R.groupD]) (by rw [R.groupD]))
  have te := diagonalMembers L tempered R.e (by rw [R.groupE]; exact yLe) R.diagE
    (reg _ (by rw [R.groupE]; exact sameKind P.q.same) (by rw [R.groupE]; exact residualBound P.q))
  have inputs := data order td te
  have lift := mixedComponentLiftFamily.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
    lem L c C hc packet range cat P N (fun _ _ => rfl) real existence A.b A.size
    (@MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)
    A.H A.hm A.hr A.traces (A.catalog P) norm (R.models inner dual order td te) R.I
    R.outside inputs.1 inputs.2
  refine ⟨lift,?_⟩
  obtain ⟨B⟩ := lift
  obtain ⟨x,q,N',y',Y,T',M,atKey,acts,_,spec,⟨z₀,ext,_,paths⟩,compare⟩ :=
    (starPacketC lemC L c C hc packet B).2
  exact compare ((lemC.scalar M spec z₀ ext paths).mp
    (starMixedAction lem.one lemC.summand (L.ops K) q N' y' T' M atKey acts))

end Langlands.Endoscopy.CoTempered
