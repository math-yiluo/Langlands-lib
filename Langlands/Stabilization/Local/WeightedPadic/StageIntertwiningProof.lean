import Langlands.Stabilization.Local.WeightedPadic.StageIntertwining
import Langlands.Stabilization.Local.WeightedPadic.StageDirection
import Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLawsProof

/-! # Simultaneous comparison of the two directions on a chamber extension -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

open private StageOperators.extend_tendsto from
  Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof
open private Transport.nearby from
  Langlands.Stabilization.Local.WeightedPadic.StandardOperatorLawsProof

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
universe u v w r

namespace StageDirection

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {P : SourceLevi X N} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}
  {ν : RealTorus Γ} {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}

private theorem phases (G : DescentGeometry C Q d) (ν : RealTorus Γ)
    (ℓ : StrongDual ℝ b) (y : Γ) :
    phase y (ν + G.A.shift (extendParam b G.a ℓ)) =
      phase y ν * phase (projectLinear Q d e y) (0 + C.shift ℓ) := by
  have hp : C.realize (projectLinear Q d e y).val =
      b.orthogonalProjectionOnto (G.A.realize y.val).val := Subtype.ext (G.project y)
  rw [phase_add, zero_add]
  simp only [RationalChambers.shift, phase_mk, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_coe, hp]
  rfl

private theorem common (C : RationalChambers L e R b) (T : ↥(parabolics R b)) :
    CommonLevi C.baseChart (C.chart T) :=
  ⟨(C.inclusions _).trans (C.inclusions T).symm, (C.origins _).trans (C.origins T).symm,
    (C.A.sameCompact _).trans (C.A.sameCompact T).symm⟩

private theorem reverse {L' : SourceLevi X M} (h : CommonLevi L L') : CommonLevi L' L :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

private theorem identify [CharZero F] (m : InnerModel Q d τ ν π) (hc : SameComposite P L Q)
    (hr : RadicalProduct P L Q) (hk : P.L.chart.K = L.L.chart.K)
    (hΛ : FullLattice Λ) (hΓ : FullLattice Γ) (hX : AdmissibleCharacter X)
    {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : OpenSubgroup (rationalPoints X.G)} {p : H →ₗ[ℂ] sections L e π 0}
    {q : V →ₗ[ℂ] sections P d τ 0} (hp : FixedBlock L e π K p) (hq : FixedBlock P d τ K q)
    (hK : K.toSubgroup ≤ L.L.chart.K) :
    ∃ j : H ≃ₗ[ℂ] V, ∀ x k, k ∈ L.L.chart.K → (q (j x)).val k = (m.T ((p x).val k)).val 1 := by
  obtain ⟨u₁, i₁⟩ := twistedInduction.{u,v,0} L e π hX hΛ
  obtain ⟨u₂, i₂⟩ := twistedInduction.{u,w,0} P d τ hX hΓ
  obtain ⟨R₁, hR₁⟩ := u₁.exists
  obtain ⟨I₁, hI₁⟩ := (i₁ _ hR₁).1.exists
  obtain ⟨R₂, hR₂⟩ := u₂.exists
  obtain ⟨I₂, hI₂⟩ := (i₂ _ hR₂).1.exists
  obtain ⟨hu, hp₀⟩ := (compositeRadical hc hr).2
  have hn := StageNormalization.of_roots e d ν hu hp₀
  obtain ⟨J, hJ, ht, _, _⟩ := twistedStages m hc hr hn R₁ I₁ R₂ I₂ hI₁ hI₂
  obtain ⟨j,hj⟩ := StageCompression.fixed hp hq hK (hk.symm ▸ hK) hΛ hΓ hX
    hR₁ hI₁ hR₂ hI₂ J ht
  refine ⟨j, fun x k hk' => ?_⟩
  rw [hj, ← hR₂ ν _ k (hk.symm ▸ hk'), hJ, hR₁ 0 _ k hk']

end StageDirection

open StageDirection

theorem stageIntertwining : StageIntertwiningStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G τ π ν m
    hΛ hΓ hX K W V S S' hW hV h₀ hν i hi T hT
  let t : ↥(parabolics R b) := ⟨T,hT⟩
  obtain ⟨U,htu,hr⟩ := G.chambers t
  obtain ⟨fw,p,m₁,m₂,A,A₂,hp,hA,hA₂,_,_,hs,he⟩ := hW.2.2.2.2.2.1 t
  obtain ⟨fv,q,n₁,n₂,A',A₂',hq,hA',hA₂',_,_,hs',he'⟩ := hV.2.2.2.2.2.1 U
  have hc := StageCompression.composite G C.A.base G.A.A.base
  have hc' := StageCompression.composite G t U
  have hL := common C t
  have hP := common G.A U
  have hk : G.A.baseChart.L.chart.K = C.baseChart.L.chart.K := G.compact
  have hk' := hP.2.2.symm.trans (hk.trans hL.2.2)
  have hK : K.toSubgroup ≤ (C.chart t).L.chart.K := hL.2.2 ▸ hW.1
  obtain ⟨j,hj⟩ := identify m hc' hr hk' hΛ hΓ hX hp hq hK
  obtain ⟨c,hc₀,hf⟩ := StageDirection.compare m hΛ hΓ hL hP hc hc' G.base hr hk hW.1
    hW.2.1 hp hV.2.1 hq hA hA' hi hj
  obtain ⟨c',hc₀',hb⟩ := StageDirection.compare m hΛ hΓ (reverse hL) (reverse hP) hc' hc hr
    G.base hk' hK hp hW.2.1 hq hV.2.1 hA₂ hA₂' hj hi
  refine ⟨U.val,U.property,htu,j.toLinearMap.toContinuousLinearMap,c,c',hc₀,hc₀',?_⟩
  filter_upwards [Transport.nearby C hW.2.2.1 h₀,
    (StageOperators.extend_tendsto b G.a).eventually (Transport.nearby G.A hV.2.2.1 hν)]
    with ℓ hℓ hℓ'
  obtain ⟨ha,hb₀⟩ := hs hℓ
  obtain ⟨ha',hb₀'⟩ := hs' hℓ'
  rw [(he 0 ℓ).1, (he 0 ℓ).2, (he' ν _).1, (he' ν _).2]
  exact ⟨hf _ ha _ ha' (phases G ν ℓ), hb _ hb₀ _ hb₀' (phases G ν ℓ)⟩

end Langlands.Stabilization.Local.WeightedPadic
