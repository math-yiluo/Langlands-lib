import Langlands.Stabilization.Local.WeightedPadic.IntertwiningBlock
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningFourier

/-! # Continuation of standard intertwining integrals for twisted Levi charts -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel Plancherel.ActualCommonLeviV3 Plancherel.ActualCommonLeviTensor
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
universe u v w r t

namespace StandardChart

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L Q : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}

omit [Module ℝ E] in
private theorem expansion_operator (B : ComplexTwist Λ → H →L[ℂ] H')
    (hB : ∀ v, FiniteExpansion (fun z => B z v)) : FiniteExpansion B := by
  let b := Module.finBasis ℂ H
  let R := fun n => (ContinuousLinearMap.smulRightL ℂ H H'
    (b.coord n).toContinuousLinearMap).toLinearMap
  have he (z : ComplexTwist Λ) : B z = ∑ n, R n (B z (b n)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    change B z x = ∑ n, b.repr x n • B z (b n)
    simp_rw [← map_smul,← map_sum,b.sum_repr]
  rw [show B = fun z => ∑ n, R n (B z (b n)) from funext he]
  exact FiniteExpansion.sum _ (fun n z => R n (B z (b n))) (fun n _ => (hB (b n)).map (R n))

private theorem finish_direction (hΛ : FullLattice Λ) (hj : Function.Injective j)
    (U : Set (ComplexTwist Λ)) (ho : IsOpen U) (a : ComplexTwist Λ)
    (ha : ∀ b, a * unitary b ∈ U) (B : ComplexTwist Λ → H →L[ℂ] H')
    (d : ComplexTwist Λ → ℂ) (hd : FiniteExpansion d) (hb : ∀ v, FiniteExpansion (fun z => B z v))
    (hn : ∀ z ∈ U, d z ≠ 0)
    (hinj : ∀ b, d (unitary b) ≠ 0 → Function.Injective (B (unitary b)))
    (ht : ∀ z ∈ U, ∃ T, StandardIntegral L Q e τ m i j z T ∧ B z = d z • T) :
    Direction m i j := by
  obtain ⟨D,hD⟩ := hd
  obtain ⟨P,hP⟩ := expansion_operator B hb
  have hnD : D ≠ 0 := by
    intro he
    apply hn _ (ha 0)
    rw [hD,he]
    simp [laurent]
  refine ⟨⟨a * unitary 0,?_⟩,⟨P,D⟩,hnD,?_,?_⟩
  · unfold region
    refine interior_maximal ?_ ho (ha 0)
    intro z hz
    obtain ⟨T,hT,_⟩ := ht z hz
    exact ⟨T,hT⟩
  · apply clears_of_translates hΛ hj a
    intro b
    obtain ⟨T,hT,he⟩ := ht _ (ha b)
    refine ⟨T,hT,?_⟩
    exact (hP _).symm.trans (he.trans (congrArg (· • T) (hD _)))
  · refine (dense_imaginary hnD).mono ?_
    intro b h
    have hd' : d (unitary b) ≠ 0 := (hD _).trans_ne h
    change Function.Injective ((laurent D (twistValues (unitary b)))⁻¹ •
      laurent P (twistValues (unitary b)))
    rw [← hP,← hD]
    intro x y hxy
    exact hinj b hd' (smul_right_injective H' (inv_ne_zero hd') hxy)

end

private theorem directional : DirectionalStatement.{u,v,r,t} := by
  intro F _ _ _ _ _ X M L Q E _ _ Λ e τ hL hΛ
  refine ⟨radical_measure L Q,?_⟩
  intro m N H _ _ _ H' _ _ _ i j fl fq hi hj
  obtain ⟨χ,s⟩ := exists_presentation L
  obtain ⟨ψ,t⟩ := exists_presentation Q
  have hc := common_centralizer hL s t
  let t' : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical := ⟨t.parabolic,t.levi.trans hc,t.radical⟩
  obtain ⟨K,hK,hl⟩ := enlarge L
  have hq : Q.L.chart.K ≤ K.toSubgroup := hL.2.2 ▸ hl
  have hχK := iwasawa s hl
  have hψK := iwasawa t hq
  obtain ⟨φ,a,Ω,hφ,ha,hΩ⟩ := commonStart.{v,u} L Q e s t hc K hK hχK hψK hL
  let E₀ := leviEquiv s
  have h₁ := leviEquiv_val s
  have h₂ : ∀ x, (E₀ x).val = Q.L.chart.i x := fun x => (h₁ x).trans (common_inclusion hL x)
  let A := inducing τ E₀
  obtain ⟨had,hf,hu⟩ := inducing_good τ E₀
  obtain ⟨p,hp⟩ := hΩ A had hf hu
  obtain ⟨B,hb,hiB,ht⟩ := restrict_block L Q e τ s t' hc E₀ h₁ h₂ φ hφ.2 K hK hχK hψK
    hl hq p m fl fq i j hi hj
  have hmon := parameter_monomial e E₀ φ hφ.2
  refine finish_direction hΛ hj.1 (φ ⁻¹' p.region) (p.isOpen_region.preimage hφ.1) a
    (fun b => show φ (a * unitary b) ∈ p.region from hp.symm ▸ ha b) B
    (fun z => p.presentation.denominator.val (φ z))
    (regular_pullback φ hmon p.presentation.denominator) hb
    (fun z hz => p.presentation.denominator_nonzero ⟨φ z,hz⟩) ?_ ht
  intro b hden
  apply hiB _ hden
  have hw : (φ (unitary b)).val ∈ unitaryCharacters (rationalPoints (parameterScheme χ)) := by
    intro g
    obtain ⟨x,hx⟩ := hmon g
    rw [hx,val_unitary]
    exact Complex.norm_exp_ofReal_mul_I _
  let y : unitaryUnramifiedCharacters (normCharacters χ) :=
    ⟨(φ (unitary b)).val,(φ (unitary b)).property,hw⟩
  refine unitary_injective χ X.D.reductive A K hK χ rfl hχK ψ hc hψK p had hf hu ?_ y hden
  intro D hD hfD huD
  obtain ⟨q,hq'⟩ := hΩ D hD hfD huD
  exact ⟨q,hq'.trans hp.symm⟩

end StandardChart

/-- Standard intertwining integrals admit the required common-level continuation. -/
theorem standardIntertwining : StandardIntertwiningStatement.{u,v,w,r,t} :=
  StandardChart.reduce StandardChart.directional StandardChart.directional

end Langlands.Stabilization.Local.WeightedPadic
