import Langlands.Endoscopy.Tempered.MixedTransferActionStatement
import Langlands.Endoscopy.Tempered.MixedCycleTransfer
import Langlands.Endoscopy.Tempered.MixedOrbital
import Langlands.Endoscopy.Tempered.MixedGenericAction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered GenericIntertwining Whittaker
open scoped Classical TensorProduct
universe u v w i g r o a e b d q h j l k s t

set_option maxHeartbeats 4600000 in
/-- From single-cycle matches to the paired generic action. -/
theorem mixedTransferAction : MixedTransferActionStatement.{u,v,w,i,g,r,o,a,e,b,d,q,h,j,l,k,s,t} := by
  intro image lifting W _ _ K B D hB x p L _ _ P₀ w T θ ε hl ho y Q U s temp ha ecr rc hp
    Y geo Φ cmp
  obtain ⟨c,Z,hZ,σ,hσ,m,R,hR,Γ,O₀⟩ := cmp
  let := hZ
  let := hR
  obtain ⟨η,hη,O,E,Single,S,ht,total,H,α,β,stable,hΦ,hS,law⟩ := O₀
  obtain ⟨A,F,hA,hF,htrans⟩ := mixedCycleTransfer.{0,e,b,d,q,q,g,g}
    (fun i => (Z i).haar) σ hσ m R hη O E Single S ht total (blocks p L) H α β Φ stable hΦ hS
  have obs := mixedOrbital.{u,v,w,i,g,r,o,a,d} image lifting D hB p L P₀ w T θ ε hl ho
    U s temp ha ecr rc hp Y geo H stable A F Set.univ Submodule.span_univ
    (fun f _ => htrans f)
  have matching := obs (fun φ k hk hm => law φ k hk (fun γ δ => by
    rw [← hA, ← hF]
    exact hm γ δ))
  obtain ⟨_, hc, hn, ⟨f, _, hf, htest⟩, htrace, operators, endpoint⟩ := matching
  refine ⟨hc, hn, htrace, operators, ?_⟩
  intro N ψ N₀ ξ hg hgl
  have generic : SignedResidualGeneric B y D s ε N₀ ξ := by
    by_cases he : y.G = Index.splitEven 0
    · exact endpoint he N₀ ξ
    exact hg he
  intro μ H₀ hH G _ _ _ _ _ _ _ P w₀ _ _ _ _ ν _ α₀ U₀ χ₀
  let : LocallyCompactSpace H₀ := hH.locallyCompactSpace
  exact mixedGenericActionOfNatural.{u,v,w,i,g,r,o,a,h,j,l,k,s,t} D p L P₀ w T θ ε hl
    U s temp ha ecr hc hn hp ⟨f,hf,htest⟩ N ψ N₀ ξ generic hgl P w₀ ν α₀ U₀ χ₀

end Langlands.Endoscopy.Tempered
