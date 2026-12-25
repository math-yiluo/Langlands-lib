import Langlands.Endoscopy.Tempered.ProjectedSupportStatement
import Langlands.Endoscopy.Tempered.ProjectedRemovalProof
import Langlands.Endoscopy.Tempered.ProjectedWeakWithCompanionsProof

/-! # Removing the simultaneous scalar on the original supported tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace

universe u v w i g r o a j t m y l e d b x s k
universe j' h' a' v' p' o' k' l' s' t'
universe jj yy ut ul uq xx uc uG uV uf uh us ub uW uY uk uR ud um un uI uS uL uJ uU uK uB uO uα uβ uγ uδ uε uη b₁ e₁
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

open Generic.ClassicalPacket Filter

set_option maxHeartbeats 5000000 in
/-- The weak comparison with transfer normalization one and copy number the
source index gives one scalar on projected and on supported tests; removing it
gives the identity on the original supported tests. -/
theorem projectedSupport : ProjectedSupportStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,b,x,s,k,j',h',a',v',p',o',k',l',s',t',jj,yy,ut,ul,uq,xx,uc,uG,uV,uf,uh,us,ub,uW,uY,uk,uR,ud,um,un,uI,uS,uL,uJ,uU,uK,uB,uO,uα,uβ,uγ,uδ,uε,uη,b₁,e₁,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux} := by
  intro Prow h
  cases h with
  | @mk _ _ _ M allowed hecr htensor F _ E _ _ _ _ _ σ hσ
    P w _ _ _ _ ν _ ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hfin
    I _ L A V _ _ ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl hsum
    U χ C R Δ hp hd ho hker hu hχ hc hl hgeom hs hm hjac I' _ pick Sₘ dₘ hstrong hfix
    hY F₁ _ _ _ _ _ X₁ X₂ hx hy A₂ V₁ V₂ matchTest
    B' _ U' χ' htest t₁ t₂ t₃ ht₁ ht₂ ht₃ S _ d hweight hstrong' hpres hlift hc₀
    ιg _ L₀ R₀ P₀ _ A₀ Hf T₀ hseed hrules hcoord Ag Mg Q
    cse _ hpat hplus href Ng Fg Dgl Cg hD hcases Treal τ Rreal ψg hsel hlocal =>
    let ix : FixedClass (L.select pick) w.levi.toMulEquiv → FixedClass L w.levi.toMulEquiv :=
      fun b => ⟨pick b.val, b.property⟩
    have hn : Prow.sourceIndex ≠ 0 := by
      unfold TablePlace.sourceIndex
      cases Prow.B.C.kind (Prow.B.P Prow.x).group <;> norm_num [ECR.Kind.index]
    obtain ⟨ε, _, _, hprop, hmatch⟩ := projectedWeakWithCompanions Prow hpres hlift hc₀ L₀ R₀ P₀ A₀ Hf T₀
      hseed hrules hcoord Ag Mg Q cse hpat hplus href Dgl Cg hD hcases Treal τ Rreal ψg P w
      (L.select pick) hY (fun b => R (ix b)) (fun b => A (ix b)) Prow.sourceIndex hn hsel
      X₁ X₂ hx hy A₂ V₁ V₂ matchTest 1 one_ne_zero hlocal
    have hres₀ := projectedRemoval Prow M allowed hecr htensor σ hσ P w ν r n len sign pos hpos μ α θ
      hμ hθ hfin L A ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl hsum U χ C R Δ
      hp hd ho hker hu hχ hc hl hgeom hs hm hjac pick dₘ hstrong hfix hY X₁ X₂ A₂ V₁ V₂ matchTest
      U' χ' htest t₁ t₂ t₃ ht₁ ht₂ ht₃ d hweight hstrong' Prow.sourceIndex 1 ε hprop hmatch
    exact (hres₀.2.2.2 rfl rfl).2

end Langlands.Endoscopy.Tempered
