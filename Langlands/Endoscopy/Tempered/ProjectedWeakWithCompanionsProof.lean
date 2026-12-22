import Langlands.Endoscopy.Tempered.ProjectedWeakWithCompanionsStatement
import Langlands.Endoscopy.Tempered.ProjectedProductProof
import Langlands.Endoscopy.Tempered.ProjectedSourceProof
import Langlands.Endoscopy.Tempered.GlobalizedWeakProof
import Langlands.Endoscopy.Tempered.CriticalSumProof

/-! # From the critical pairs to the projected distributions -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization TablePlace HarmonicAnalysis

section
universe j x c g v f h s a w y k r d b e u t u' t' m n l p i o z
namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] {B : Signs ι} {A : B.Presentation.{j,x}} {cse : Regime}
    [Fintype (X A cse)] {N : Lifts.{x,c} (X A cse)} {F : Type f}
    {D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F} {C : ComponentTerms.{u,t}}

private theorem sum_companion (hD : D.Inputs) (hc : C.Generic)
    (hs : C.SummedOn.{u,t,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e} Finset.univ)
    {ρ : B.raw → C.S} (hp : PureAt A cse D C ρ) (α : A.S ≃ C.S)
    (hα : ∀ a, α (A.project a) = ρ a) (he : cse = .symplecticDouble) :
    D.comparison.Summed := by
  obtain ⟨index, test, hi, ht⟩ := hp
  have eq : index = fun i => α i.val := by
    funext i
    obtain ⟨a, ha⟩ := A.onto i.val
    exact (hi i a ha).trans ((hα a).symm.trans (congrArg α ha))
  rw [eq] at ht
  obtain ⟨L, _, _⟩ := pureLocalization A cse D hD C Finset.univ α (by intro p; rw [he]; simp [InSum]) test ht
  exact hs.2.2 D.comparison hc L

private theorem companion_sum (hD : D.Inputs)
    (h : ArthurCompanion.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z} A cse D ∨
      MokCompanion.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,m,n,l,p,i,o,z} A cse D) :
    D.comparison.Summed := by
  rcases h with ⟨he,P,hc,ht⟩ | ⟨he,P,tag,hl,hp⟩
  · have hsum := arthurSummed.{u',t',u,t,m,n,l,p,i,o,z,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e}
    obtain ⟨ρ, hρ, hk, _, hp⟩ := ht
    have eq (a b : B.raw) : ρ a = ρ b ↔ A.project a = A.project b := by
      rw [← sub_eq_zero, ← map_sub, hk, ← A.zero, map_sub, sub_eq_zero]
    obtain ⟨σ, hσ⟩ := A.onto.hasRightInverse
    let f : A.S → P.Cv.S := fun p => (ρ (σ p)).toMul
    have hf (a : B.raw) : f (A.project a) = (ρ a).toMul := by
      exact congrArg Additive.toMul ((eq _ _).mpr (hσ _))
    have bij : Function.Bijective f := by
      constructor
      · intro p q h
        have he := (eq (σ p) (σ q)).mp (Additive.toMul.injective h)
        rwa [hσ p, hσ q] at he
      · intro y
        obtain ⟨a, ha⟩ := hρ (Additive.ofMul y)
        exact ⟨A.project a, (hf a).trans (congrArg Additive.toMul ha)⟩
    let α := Equiv.ofBijective f bij
    exact sum_companion hD hc (hsum.2.1 P).2 hp α hf he
  · have hsum := mokSummed.{u,t,m,n,l,p,i,o,z,x,f,h,s,y,k,max a r,max x f h s y k a r d w b e}
    obtain ⟨α, hα⟩ := (mokSigns A).1 (MokComponents.odd2 1) tag hl
    exact sum_companion hD P.genericV (hsum.2.1 P).2.2.2.2.1 hp (α.trans P.locV.toEquiv)
      (fun a => congrArg P.locV (hα.2 a)) he

end WeakGlobalization.Signs

end

universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe j' v' j₁ b₁ h₁ z₁ e₁
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

private theorem pure_matches {P : TablePlace.{u,v,w,i,g,r,o,a}}
    {X : Type x} {N : Lifts.{x,c} X} {F : Type f} {D : Place.{x,c,G,V,f,h} N F}
    {i : X} {φ : SchwartzBruhat P.H → F}
    {H J : Type h₁} [Group H] [TopologicalSpace H] [Group J] [TopologicalSpace J]
    {β : (H × J) ≃ₜ* P.orderedPair} {c : H ≃ₜ* H} {d : J ≃ₜ* J}
    {M : SchwartzBruhat P.H → SchwartzBruhat (H × J) → Prop} {u₀ : ℂ}
    (hp : P.ProjectedAt (D.target i) φ β c d M u₀) : P.TargetAt D i φ := by
  obtain ⟨δ,hp,hv,hm,_⟩ := hp
  let t (p : P.pair.Tests) := pairRestriction P.positiveGroup P.negativeGroup δ (P.productTest p)
  choose ψ hψ using fun p => hp (t p)
  refine ⟨ψ, ?_, ?_⟩
  · intro p
    rw [Transfer.value, hψ, hv]
    exact (congrArg P.productForm (pairExtension_restriction _ _ δ _
      (P.productTest_support p))).trans (P.productForm_test p)
  · intro f p h γ
    change _ = ((D.target i).stable γ).raw ((D.target i).target.eval (ψ p))
    rw [hψ]
    exact hm f p h γ

private theorem project_smul {H J : Type h₁} [Group H] [TopologicalSpace H]
    [Group J] [TopologicalSpace J] (c : H ≃ₜ* H) (d : J ≃ₜ* J)
    (z : ℂ) (s : SchwartzBruhat (H × J)) :
    projectPair c d (z • s) = z • projectPair c d s := by
  have h (b : (H × J) ≃ₜ* (H × J)) (t : SchwartzBruhat (H × J)) :
      outerAverage b (z • t) = z • outerAverage b t := by
    rw [outerAverage, outerAverage, map_smul, ← smul_add, smul_comm]
  rw [projectPair, h, h]
  rfl

set_option maxHeartbeats 1500000 in
theorem projectedWeakWithCompanions : ProjectedWeakWithCompanionsStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux} := by
  intro P _ _ _ hpres hlift hc ι _ L₀ R₀ P₀ _ A₀ Hf T₀ hseed hrules hcoord A M Q cse _ hpat hplus
    href N F D C hD hcases Treal τ Rreal ψ P₁ w₁ J₁ _ ρ I₁ π Y hY R₁ A₁ T n₁ hn hs
    F₁ _ _ _ _ _ X₁ X₂ hx hy A₂ V₁ V₂ matchTest u₀ hu₀ β₀ hlocal op st a
  obtain ⟨hd,ha,_,hsource⟩ := projectedSource.{u,v,w,i,g,r,o,a,j,y,t,l,q,j',max g v',x,c,G,V,f,h}
    P hc Y hY T n₁ hn hs
  obtain ⟨J₀,a₀,i,htag,ha₀,hi,e,he,hweak,htable⟩ := globalizedWeak P hpres hlift hd L₀ R₀ P₀
    A₀ Hf T₀ hseed hrules hcoord A M Q cse hpat hplus href D C hD
    (fun h₁ h₂ h₃ => (hcases h₁ h₂ h₃).elim (criticalSum A cse D hD) (Signs.companion_sum hD)) Treal τ Rreal ψ
    (by
      intro J hJ k _loc hN hS
      obtain ⟨⟨φ,hφ,hat⟩,haux,hreal⟩ := hlocal J hJ k hN hS
      exact ⟨⟨φ,hφ,pure_matches hat⟩,haux,hreal⟩)
  have hp : Signs.AtPacket Q J₀ (Q.project a₀) (P.p.component P.z) := by
    obtain ⟨mark, hinj, hmark⟩ := packetSigns Q J₀
    intro a y hy
    rw [← hinj.eq_iff, ((hmark a).2 y hy).1, ((hmark a₀).2 _ ha₀).1]
  obtain ⟨⟨φ,hφ,δ,hreal,hv,_,hm⟩,_,_⟩ := hlocal J₀ htag i
    (by rw [D.distinguished.loc.operatorSquare, N.operatorClass, hi]; exact hp)
    (by rw [D.distinguished.loc.stableSquare, N.stableClass, hi]; exact hp)
  have ht := (standardRow P hpres L₀ R₀ Q cse hpat hplus href).1
  obtain ⟨χ,hχ,hst⟩ := (projectedProduct P hpres ht X₁ X₂ hx hy A₂ V₁ V₂).2
    (D.distinguished.target i) δ hreal hv
  have prop (f s) (h : matchTest f (u₀ • s)) :
      st (projectPair V₁.c V₂.c s) = e * (a * op (outerAverage P.c f)) := by
    have hm' : (D.distinguished.target i).Matches (φ f) (χ (projectPair V₁.c V₂.c s)) := by
      intro γ
      change _ = ((D.distinguished.target i).stable γ).raw
        ((D.distinguished.target i).target.eval (χ (projectPair V₁.c V₂.c s)))
      rw [funext (hχ _)]
      exact hm f s h γ
    exact (hst s).symm.trans ((hweak _ _ hm').trans
      (congrArg (fun y => e * y) (hsource D.distinguished i φ hφ f)))
  refine ⟨e, he, mul_ne_zero hu₀ (mul_ne_zero he ha), ?_, htable⟩
  rintro _ _ ⟨f,s,hfs,rfl,rfl⟩
  have h := prop f (u₀⁻¹ • s) (by simpa only [smul_inv_smul₀ hu₀] using hfs)
  calc
    st (projectPair V₁.c V₂.c s) = st (projectPair V₁.c V₂.c (u₀ • (u₀⁻¹ • s))) := by
      rw [smul_inv_smul₀ hu₀]
    _ = u₀ * (e * a) * op (outerAverage P.c f) := by
      rw [project_smul, map_smul, h, smul_eq_mul, mul_assoc, mul_assoc]

/-- The comparison restricted to the original Arthur and Mok cases. -/
theorem projectedWeak : ProjectedWeakStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux} := by
  intro P _ _ _ hpres hlift hc ι _ L₀ R₀ P₀ _ A₀ Hf T₀ hseed hrules hcoord A M Q cse _ hpat hplus
    href N F D C hD hcases
  exact projectedWeakWithCompanions P hpres hlift hc L₀ R₀ P₀ A₀ Hf T₀ hseed hrules hcoord
    A M Q cse hpat hplus href D C hD (fun h₁ h₂ h₃ => Or.inl (hcases h₁ h₂ h₃))

end Langlands.Endoscopy.Tempered
