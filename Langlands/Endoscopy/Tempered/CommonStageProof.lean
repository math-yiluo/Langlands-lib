import Langlands.Endoscopy.Tempered.CommonStageStatement
import Langlands.Endoscopy.Tempered.ExteriorCell
import Langlands.Endoscopy.Tempered.SelectedFiniteProof
import Langlands.Endoscopy.Tempered.OuterSupportProof
import Langlands.Endoscopy.Tempered.InducedStageProof
import Langlands.Topology.LocallyProfiniteProof

noncomputable section
open scoped Classical
set_option maxHeartbeats 5000000
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification InducedLabels MeasureTheory

universe u v w i g r o a j l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux
universe j' v' t' k' s' j₁ b₁ h₁ z₁ e₁ p₁ t₁ o₁ k₁ l₁
universe j₂ t₂ q₂ f₂ k₂ y₂ u₂ α₂ β₂ γ₂ δ₂

private theorem group_basis (H : Type g) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [T2Space H] : NonarchimedeanGroup H := by
  refine ⟨fun U hU => ?_⟩
  obtain ⟨J, _, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig H).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
  exact ⟨J, hJ⟩

/-- Support at one word from the common rows and the residual inputs alone. -/
theorem commonSupportedWord (P : TablePlace.{u,v,w,i,g,r,o,a}) {restricted : Prop}
    (hr : restricted) (hp : P.B.Paired P.p.residual)
    (hf : (P.B.packet P.p.residual).MultiplicityFree)
    (hl : ∀ b : Key P.K, b.G = P.p.residual.G → b.G.Smaller P.x.G → b.G.Tempered b.ψ → P.D.ECR2 b)
    (h : P.CommonRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j',v',t',k',s',j₁,b₁,h₁,z₁,e₁,p₁,t₁,o₁,k₁,l₁,j₂,t₂,q₂,f₂,k₂,y₂,u₂,α₂,β₂,γ₂,δ₂} restricted) :
    Supported P.R P.p P.z := by
  let _ := group_basis (P.B.group P.x).X
  let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
  have : P.haar.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal P.H
    (P.B.group P.x).identity.isOpen (P.B.group P.x).haar
  let _ := group_basis P.H
  obtain ⟨D, cases⟩ := h hp hf hl
  obtain ⟨ordinary, exterior⟩ := signedPlaceAction P D
  rcases cases with ⟨Y₀, X, adm, ho, A, htest, ⟨rows⟩⟩ | ⟨he, ⟨E⟩⟩
  · have hY : Y₀.Conditions.{u,v,w,i,g,r,o,a,j',v',t',j,l,q} := by
      refine ⟨A.closed, A.unipotent, A.compact, A.limit, A.kernel, A.geometry, A.smooth,
        A.multiplicity, A.strong, A.fixed, ?_, A.selection, ho.elim (ordinary Y₀.N Y₀.η)
          (commonCell P D Y₀.N Y₀.η)⟩
      intro K
      exact ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (P.R.linear.Levi P.p)).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ (K.isOpen.mem_nhds K.one_mem)
    exact (selectedFinite P Y₀ X adm D.presents hY htest rows).2.2.2.2.1
  · let _ := E.finite
    let _ := E.points
    let _ := E.monoid
    exact (outerSupport P D.presents D.tempered
      (he.elim (fun h => exterior h) (exteriorCell P D)) E.D E.i₀ E.inputs (E.summed hr)
      E.distinguished E.auxiliary E.levi E.coord E.injective E.covers E.independent E.realizes).1

/-- The signed rows embed into the common rows on both branches. -/
theorem signedSupportedWord (P : TablePlace.{u,v,w,i,g,r,o,a}) {restricted : Prop}
    (hr : restricted) (hp : P.B.Paired P.p.residual)
    (hf : (P.B.packet P.p.residual).MultiplicityFree)
    (hl : ∀ b : Key P.K, b.G = P.p.residual.G → b.G.Smaller P.x.G → b.G.Tempered b.ψ → P.D.ECR2 b)
    (h : P.SignedRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j',v',t',k',s',j₁,b₁,h₁,z₁,e₁,p₁,t₁,o₁,k₁,l₁,j₂,t₂,q₂,f₂,k₂,y₂,u₂,α₂,β₂,γ₂,δ₂} restricted) :
    Supported P.R P.p P.z := by
  apply commonSupportedWord P hr hp hf hl
  intro _ _ _ _ hp' hf' hl'
  obtain ⟨D, hD⟩ := h hp' hf' hl'
  refine ⟨D, ?_⟩
  rcases hD with ⟨Y₀, X, adm, ho, rest⟩ | ⟨he, ext⟩
  · exact Or.inl ⟨Y₀, X, adm, Or.inl ho, rest⟩
  · exact Or.inr ⟨Or.inl he, ext⟩

private theorem smaller_relations {W₀ : Type u} [Group W₀] [TopologicalSpace W₀]
    {L₀ : LocalSystem.{u,v,w,i,g,r,o,a} W₀} {C : Comparisons W₀}
    {G₀ : Index (Quadratic W₀)} (below : (L₀.claims C).Below G₀)
    {K₀ : Option (Quadratic W₀)} (y : Key K₀) (hy : y.G.Smaller G₀) (ht : y.G.Tempered y.ψ) :
    (L₀.table K₀).Paired y ∧ ((L₀.table K₀).packet y).MultiplicityFree ∧ (L₀.transfer K₀).ECR2 y := by
  obtain ⟨H, rfl, φ⟩ := y
  have h := (below H hy).2.1 φ ht
  exact ⟨h.1.1.1, h.2.1, h.1.1.2.2⟩

theorem commonStage : CommonStageStatement.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j',v',t',k',s',j₁,b₁,h₁,z₁,e₁,p₁,t₁,o₁,k₁,l₁,j₂,t₂,q₂,f₂,k₂,y₂,u₂,α₂,β₂,γ₂,δ₂} := by
  intro W₀ _ _ L₀ C G₀ φ below hr ht q₀ A H hrows
  have ht' : q₀.residual.G.Tempered q₀.residual.ψ := by
    apply (L₀.presents _ _).2.mpr
    intro b hb
    apply (L₀.presents G₀.extension (G₀.key φ)).2.mp ht
    rw [q₀.blocks]
    simp [hb]
  obtain ⟨hp, hf, _⟩ := smaller_relations below q₀.residual (q₀.proper H.proper).smaller ht'
  apply inducedStage L₀ C G₀ φ below ht q₀ A H
  intro z hz
  obtain ⟨τ, hτ⟩ := hrows z hz
  exact commonSupportedWord (wordPlace L₀ G₀ φ q₀ z τ) hr hp hf
    (fun b _ hb ht₁ => (smaller_relations below b hb ht₁).2.2) hτ

end Langlands.Endoscopy.Tempered
