import Langlands.Endoscopy.Tempered.ClassicalWeakStatement
import Langlands.Endoscopy.Tempered.GlobalizedWeakProof
import Langlands.Endoscopy.Tempered.SelectedTraceProof
import Langlands.Endoscopy.Tempered.CriticalSumProof

/-! # Weak proportionality for the paired self-maps -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization TablePlace HarmonicAnalysis

universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe j' v' t' h' b' w' z' p'
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

/-- If the local target test `h` is represented by `u₀ • h` in the connected
matching relation, its character value contributes the factor `u₀`. -/
theorem proportional_target_smul {G : Type g} [TopologicalSpace G] {H : Type h} [TopologicalSpace H]
    {matchTest : SchwartzBruhat G → SchwartzBruhat H → Prop} {op : Distribution G}
    {st : Distribution H} {u₀ e : ℂ} (hu₀ : u₀ ≠ 0)
    (hp : Proportional (fun f h => matchTest f (u₀ • h)) op st e) :
    Proportional matchTest op st (u₀ * e) := by
  intro f h hm
  have h' := hp f (u₀⁻¹ • h) (by simpa only [smul_inv_smul₀ hu₀] using hm)
  calc
    st h = st (u₀ • (u₀⁻¹ • h)) := by rw [smul_inv_smul₀ hu₀]
    _ = u₀ * e * op f := by rw [map_smul, h', smul_eq_mul, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The weak identity for the selected fixed Levi classes, from the Arthur or
Mok pair data on the critical global family. -/
theorem classicalWeak : ClassicalWeakStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,j',v',t',h',b',w',z',p',uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux} := by
  intro P _ _ _ hpres hlift hd ι _ L₀ R₀ P₀ _ A₀ Hf T₀ hseed hrules hcoord A M Q cse _ hpat hplus
    href N F D C hD hcases Treal τ Rreal ψ P₁ w₁ J₁ _ ρ I₁ π Y hY R₁ A₁ T ε₁ hε hc S₁ n₁ hn hcount
    H _ _ _ _ _ _ _ _ ν _ Z _ σ weight matchTest m₁ hm u₀ hu₀ hlocal op st a b
  obtain ⟨J₀,a₀,i,htag,ha₀,hi,e,he,hweak,htable⟩ := globalizedWeak P hpres hlift hd L₀ R₀ P₀
    A₀ Hf T₀ hseed hrules hcoord A M Q cse hpat hplus href D C hD
    (fun ha hf hs => criticalSum A cse D hD (hcases ha hf hs)) Treal τ Rreal ψ
    (by
      intro J hJ k _loc hN hS
      obtain ⟨⟨φ,hφ,hpair,_⟩,haux,hreal⟩ := hlocal J hJ k hN hS
      exact ⟨⟨φ,hφ,hpair⟩,haux,hreal⟩)
  have hp : Signs.AtPacket Q J₀ (Q.project a₀) (P.p.component P.z) := by
    obtain ⟨mark, hinj, hmark⟩ := packetSigns Q J₀
    intro a y hy
    rw [← hinj.eq_iff, ((hmark a).2 y hy).1, ((hmark a₀).2 _ ha₀).1]
  obtain ⟨⟨φ,⟨e',hμ,hmodel,hφ⟩,_,χ,hχ,hmatch⟩,_,_⟩ := hlocal J₀ htag i
    (by rw [D.distinguished.loc.operatorSquare, N.operatorClass, hi]; exact hp)
    (by rw [D.distinguished.loc.stableSquare, N.stableClass, hi]; exact hp)
  have hb := ((transportedAction P).2 D.distinguished i e' hμ hmodel φ hφ).1
  obtain ⟨ha,hb',_,_,hcomp⟩ := selectedTrace P D.distinguished i φ hb ε₁ hε hc Y hY T S₁
    n₁ hn hcount ν σ weight χ m₁ hm hχ
  obtain ⟨scaled,unscaled⟩ := hcomp (fun f h => matchTest f (u₀ • h)) hmatch e hweak
  exact ⟨e, he, proportional_target_smul hu₀ scaled,
    ⟨mul_ne_zero hu₀ (mul_ne_zero (mul_ne_zero (inv_ne_zero hb') he) ha),
      proportional_target_smul hu₀ unscaled⟩, htable⟩

end Langlands.Endoscopy.Tempered
