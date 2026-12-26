import Langlands.Endoscopy.Tempered.SelectedFiniteStatement
import Langlands.Endoscopy.Tempered.SelectedSupportProof
import Langlands.Endoscopy.Tempered.FiniteWeakProof
import Langlands.Endoscopy.Tempered.PacketOrbitsProof

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open TablePlace MeasureTheory

universe u v w i g r o a j l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux
universe j' v' t' k' s' j₁ b₁ h₁ z₁ e₁ p₁ t₁ o₁ k₁ l₁

set_option maxHeartbeats 5000000 in
theorem selectedFinite : SelectedFiniteStatement.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j',v',t',k',s',j₁,b₁,h₁,z₁,e₁,p₁,t₁,o₁,k₁,l₁} := by
  intro P _ _ _ Y₀ X adm hpres H htest D
  let _ := D.finite
  let _ := D.compact
  let _ := D.finiteSigns
  have hmap : Measure.map P.c.symm P.haar = P.haar := by
    have hinv : P.c.symm = P.c := by
      apply ContinuousMulEquiv.ext
      intro y
      exact P.c.injective ((P.c.apply_symm_apply y).trans (D.involutive y).symm)
    rw [hinv]
    rcases H.selection with ⟨Cv, _⟩ | ⟨In, _⟩
    · exact Cv.preserves.map_eq
    · exact In.preserves.map_eq
  obtain ⟨hext, hn, z, _, hprop, htable, hu⟩ := finiteWeak P hpres D.lift D.involutive D.L₀ D.R₀
    D.P₀ D.A₀ D.Hf D.T₀ D.seed D.rules D.coordinates D.A D.M D.Q D.cse D.pattern D.plus
    D.reflects D.D D.C D.inputs D.cases D.Treal D.τ D.Rreal D.ψ Y₀.par Y₀.lift Y₀.ρ adm
    Y₀.intertwine Y₀.pairing H.selection X.left X.right X.pos X.neg X.product X.first X.second
    X.matchTest (by
      intro J₀ hJ i _loc hN hS
      obtain ⟨rows, hrest⟩ := D.rows J₀ hJ i hN hS
      exact ⟨packetOrbits P D.involutive hmap X.left X.right X.first X.second D.D.distinguished
        i rows X.matchTest (fun _ _ h => h), hrest⟩)
  obtain ⟨hz, heq, hval, hs⟩ := selectedSupport P Y₀ X adm H htest z ⟨hprop, htable⟩
  exact ⟨hext, hn, heq, hval, hs, fun h z' hp => (hu h z' hp).trans hz⟩

end Langlands.Endoscopy.Tempered
