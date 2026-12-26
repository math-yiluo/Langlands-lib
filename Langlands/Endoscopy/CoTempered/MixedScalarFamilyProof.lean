import Langlands.Endoscopy.CoTempered.MixedScalarFamily
import Langlands.Endoscopy.CoTempered.MixedLiftFamilyProof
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

private theorem diagonalMembers {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {G : Index (Quadratic V)} (input : L.TemperedInput G)
    {K : Option (Quadratic V)} (x : Key K) (bound : x.G.degree ≤ G.degree)
    (diag : x.G.Tempered x.ψ) : (L.table K).TemperedMembers x := by
  cases x with
  | mk H eq ψ =>
    subst K
    intro j
    exact (input H bound ψ diag).2.1 _ (((L.table H.extension).packet (H.key ψ)).toSupport j).2

set_option maxHeartbeats 6000000 in
theorem mixedScalarFamily :
    MixedScalarFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} := by
  intro lem lemC V grp top L K Λ S W inst ok c C hc packet tempered range cat models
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
  have td := diagonalMembers L tempered R.d (by rw [R.groupD]; exact (residualBound P.q).trans yLe)
    R.diagD
  have te := diagonalMembers L tempered R.e (by rw [R.groupE]; exact yLe) R.diagE
  have inputs := data order td te
  have lift := mixedLiftFamily.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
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
