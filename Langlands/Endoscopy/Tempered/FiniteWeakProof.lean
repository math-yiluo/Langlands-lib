import Langlands.Endoscopy.Tempered.FiniteWeakStatement
import Langlands.Endoscopy.Tempered.FiniteSelectionProof
import Langlands.Endoscopy.Tempered.ProjectedWeakWithCompanionsProof
import Langlands.Topology.LocallyProfiniteProof

/-! # A common scalar from finite local models -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization TablePlace FiniteLocal HarmonicAnalysis MeasureTheory

universe u v w i g r o a j l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe j' v' j₁ b₁ h₁ z₁ e₁
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

private theorem levi_cofinal (P : TablePlace.{u,v,w,i,g,r,o,a})
    (K : OpenSubgroup (P.R.linear.Levi P.p)) : ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K := by
  exact ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (P.R.linear.Levi P.p)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ (K.isOpen.mem_nhds K.one_mem)

private theorem finite_detection (P : TablePlace.{u,v,w,i,g,r,o,a})
    (h : Nonempty (Cover.{u,v,w,i,g,r,o,a,j,l,q} P) ∨ Nonempty (Inside.{u,v,w,i,g,r,o,a,l,q} P)) :
    P.LocalDetection.{u,v,w,i,g,r,o,a,j,max g r,0,l,q} := by
  let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
  let : NonarchimedeanGroup P.H := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨J, _, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig P.H).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨J, hJ⟩
  rcases h with h | h <;> obtain ⟨D⟩ := h
  · exact Or.inl (coverResult P (levi_cofinal P) D)
  · exact Or.inr (insideResult P (levi_cofinal P) D)

private theorem on_average (P : TablePlace.{u,v,w,i,g,r,o,a})
    [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    (h : P.LocalDetection.{u,v,w,i,g,r,o,a,j,max g r,0,l,q}) :
    (∀ f, P.R.value P.p P.z (P.extend (outerAverage P.c f)) = P.R.value P.p P.z (P.extend f)) ∧
    ∃ f, P.R.value P.p P.z (P.extend (outerAverage P.c f)) ≠ 0 := by
  rcases h with h | h <;> obtain ⟨D⟩ := h
  · have hd := tableOperatorDetection P.R P.p P.z P.haar rfl D.ε P.c D.conj D.preserves
      D.Y D.adm D.T D.S
    exact ⟨fun f => (hd.1 f).1, hd.2 D.U D.χ D.split D.d₀ D.line D.unique D.occurs D.surj⟩
  · obtain ⟨hv, f, hf, hn⟩ := twoCosetDetection P D
    exact ⟨fun f => (hv f).1, f, by rwa [hf]⟩

set_option maxHeartbeats 6500000 in
theorem finiteWeak : FiniteWeakStatement.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux} := by
  intro P _ _ _ hpres hlift hc ι _ L₀ R₀ P₀ _ A₀ Hf T₀ hseed hrules hcoord A M Q cse _ hpat hplus
    href N F D C hD hcases Treal τ Rreal ψ P₁ w₁ J₁ _ ρ I₁ π Y hY R₁ A₁ T hs
    F₁ _ _ _ _ _ X₁ X₂ hx hy A₂ V₁ V₂ matchTest β₀ hlocal op st rel s
  obtain ⟨hn, hscale, hsel⟩ := finiteSelection P (levi_cofinal P) Y T hs
  obtain ⟨hd, _, hv, _⟩ := projectedSource.{u,v,w,i,g,r,o,a,j,max g r,0,l,q,j',max g v',x,c,G,V,f,h}
    P hc Y hY T P.sourceIndex hn hsel
  obtain ⟨ha, f₀, hn₀⟩ := on_average P hd
  have htrace (f) : P.R.value P.p P.z (P.extend (outerAverage P.c f)) = op (outerAverage P.c f) := by
    rw [hv, hscale, one_mul]
  rw [htrace] at hn₀
  obtain ⟨e, he, _, hp, htable⟩ := projectedWeakWithCompanions P hpres hlift hc L₀ R₀ P₀ A₀ Hf T₀
    hseed hrules hcoord A M Q cse hpat hplus href D C hD hcases Treal τ Rreal ψ P₁ w₁
    ρ hY R₁ A₁ P.sourceIndex hn hsel X₁ X₂ hx hy A₂ V₁ V₂ matchTest 1 one_ne_zero (by
      intro J hJ k _loc hN hS
      obtain ⟨hφ, haux, hreal⟩ := hlocal J hJ k hN hS
      refine ⟨hφ, fun v => ?_, hreal⟩
      obtain ⟨Q', hgeom, hφ'⟩ := haux v
      exact ⟨Q', finite_detection Q' hgeom, hφ'⟩)
  rw [hscale, mul_one, one_mul] at hp
  refine ⟨fun f => (ha f).symm.trans (htrace f), ⟨f₀, hn₀⟩, e, he, hp, htable, ?_⟩
  intro hmatch z hz
  obtain ⟨p, hp₀⟩ := hmatch f₀
  have hm : rel (outerAverage P.c f₀) (projectPair V₁.c V₂.c p) := ⟨f₀, p, hp₀, rfl, rfl⟩
  exact mul_right_cancel₀ hn₀ ((hz _ _ hm).symm.trans (hp _ _ hm))

end Langlands.Endoscopy.Tempered
