import Langlands.Stabilization.Local.WeightedPadic.ShiftedStageIntertwining
import Langlands.Stabilization.Local.WeightedPadic.StageIntertwiningProof
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningReduction

/-! # Comparison of replacement fractions on translated outer tori -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily StandardChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

open private StageDirection.common StageDirection.reverse StageDirection.identify
  StageDirection.phases from Langlands.Stabilization.Local.WeightedPadic.StageIntertwiningProof

universe u v w r

namespace StageDirection

private theorem invertible {H H' V V' : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H'] [NormedSpace ℂ H']
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
    {i : H ≃ₗ[ℂ] V} {j : H' ≃ₗ[ℂ] V'} {A : H →L[ℂ] H'} {D : V →L[ℂ] V'}
    {c : ℂ} (hc : c ≠ 0) (ha : A.IsInvertible) (h : ∀ x, j (A x) = c • D (i x)) :
    D.IsInvertible := by
  obtain ⟨a,rfl⟩ := ha
  have hb : Function.Bijective D := by
    constructor
    · intro x y he
      obtain ⟨u,rfl⟩ := i.surjective x
      obtain ⟨v,rfl⟩ := i.surjective y
      apply congrArg i
      apply a.injective
      apply j.injective
      exact (h u).trans ((congrArg (c • ·) he).trans (h v).symm)
    · intro y
      obtain ⟨x,hx⟩ := (j.surjective.comp a.surjective) (c • y)
      exact ⟨i x, smul_right_injective _ hc ((h x).symm.trans hx)⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

private theorem projected_compact {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
    {L L' : SourceLevi X M} {Q : SourceLevi M N} {P P' : SourceLevi X N}
    (e : Weighted.HeightImage M.α ≃+ Λ) (d : Weighted.HeightImage N.α ≃+ Γ)
    (hL : CommonLevi L L') (hP : CommonLevi P P')
    (hc : SameComposite P L Q) (hc' : SameComposite P' L' Q)
    (hr : RadicalProduct P L Q) (hr' : RadicalProduct P' L' Q)
    (hk : P.L.chart.K = L.L.chart.K) (m : RadicalMeasure L L') (n : RadicalMeasure P P')
    (k : P'.L.chart.K) (x : Λ) :
    IsCompact {z | projectLinear Q d e (qHeight P d P' k.val z) = x} := by
  obtain ⟨J,hJ,_⟩ := stageRadicalQuotient hL hP hc hc' hr hr' m n
  have kl : k.val ∈ L'.L.chart.K := by
    rw [← hL.2.2, ← hk, hP.2.2]
    exact k.property
  have he : J ⁻¹' {z | projectLinear Q d e (qHeight P d P' k.val z) = x} =
      {z | qHeight L e L' k.val z = x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, project_qHeight hc hr hk hJ]
  rw [← Set.image_preimage_eq {z | projectLinear Q d e (qHeight P d P' k.val z) = x}
    J.surjective, he]
  exact (intertwiningHeightFiber L L' e hL ⟨k.val,kl⟩ x).image J.continuous

end StageDirection

open StageDirection

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem shiftedStageIntertwining : ShiftedStageIntertwiningStatement.{u,v,w,r} := by
  intro hproj F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G τ π ν m
    hΛ hΓ hX pull hdual K W V S S' hW hV i hi T
  obtain ⟨U,htu,hr⟩ := G.chambers T
  obtain ⟨fw,p,m₁,m₂,A,A₂,hp,hA,hA₂,_,_,hs,he⟩ := hW.2.2.2.2.2.1 T
  obtain ⟨fv,q,n₁,n₂,B₁,B₂,hq,hB₁,hB₂,_,_,hs',he'⟩ := hV.2.2.2.2.2.1 U
  have hc := StageCompression.composite G C.A.base G.A.A.base
  have hc' := StageCompression.composite G T U
  have hL := StageDirection.common C T
  have hP := StageDirection.common G.A U
  have hL' := StageDirection.reverse hL
  have hP' := StageDirection.reverse hP
  have hk : G.A.baseChart.L.chart.K = C.baseChart.L.chart.K := G.compact
  have hk' := hP.2.2.symm.trans (hk.trans hL.2.2)
  have hK : K.toSubgroup ≤ (C.chart T).L.chart.K := hL.2.2 ▸ hW.1
  obtain ⟨j,hj⟩ := StageDirection.identify m hc' hr hk' hΛ hΓ hX hp hq hK
  obtain ⟨J,hJ,hd⟩ := hproj G.A τ hΓ K hV.1 G.A.A.base U V.incl q hV.2.1 hq n₁ B₁ hB₁
    (projectLinear Q d e) (projected_compact e d hL hP hc hc' G.base hr hk m₁ n₁)
  obtain ⟨J',hJ',hd'⟩ := hproj G.A τ hΓ K hV.1 U G.A.A.base q V.incl hq hV.2.1 n₂ B₂ hB₂
    (projectLinear Q d e) (projected_compact e d hL' hP' hc' hc hr G.base hk' m₂ n₂)
  obtain ⟨c,hc₀,hf⟩ := compare_of_den_ne m hΛ hΓ hL hP hc hc' G.base hr hk hW.1
    hW.2.1 hp hV.2.1 hq hA hJ hi hj
  obtain ⟨c',hc₀',hb⟩ := compare_of_den_ne m hΛ hΓ hL' hP' hc' hc hr
    G.base hk' hK hp hW.2.1 hq hV.2.1 hA₂ hJ' hj hi
  refine ⟨U,htu,j,c,c',J,J',hc₀,hc₀',?_,?_,?_⟩
  · intro t
    exact ⟨(hd pull hdual t).1,(hd pull hdual t).2,hd' pull hdual t⟩
  · intro t ℓ z hz hz₁ hz₂
    obtain ⟨h₁,h₂⟩ := hs' hz
    rw [(he' t ℓ).1, (he' t ℓ).2]
    exact ⟨agree hq.1 hB₁ hJ z h₁.1 hz₁, agree hV.2.1.1 hB₂ hJ' z h₂.1 hz₂⟩
  · intro s ℓ z hz hz₁ hz₂
    have hphase : ∀ y, phase y z = phase y ν * phase (projectLinear Q d e y) (s + C.shift ℓ) := by
      intro y
      unfold z
      rw [StageDirection.phases G (ν + pull s) ℓ y, zero_add, phase_add, hdual, phase_add, mul_assoc]
    obtain ⟨h₁,h₂⟩ := hs hz
    have h₃ := hf _ h₁.1 z hz₁ hphase
    have h₄ := hb _ h₂.1 z hz₂ hphase
    rw [(he s ℓ).1, (he s ℓ).2]
    exact ⟨invertible hc₀ h₁.2 h₃, invertible hc₀' h₂.2 h₄, h₃, h₄⟩

end Langlands.Stabilization.Local.WeightedPadic
