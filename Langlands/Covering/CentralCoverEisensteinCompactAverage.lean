import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Covering.CentralCoverEisensteinConvolution
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicTwistedConvolution
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy

/-! # Compact right averages of the regular covering Eisenstein series

For a compact subgroup `B` of a finite central covering lying over the Iwasawa compact subgroup
`K`, the right average `∫_B a(k) f(x k) dν(k)` commutes with the parameter twist
(`coverRightCompactKernelAverage_parameterTwist`) and, in the regular region of absolute
convergence, with the Eisenstein series
(`exists_regular_compactAverage_eisensteinSeries`). In the same region the Eisenstein series of
the function and of its averages are holomorphic in the parameter at each point, in every linear
coordinate system (`exists_regular_differentiableOn_eisensteinSeries`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

section Interchange

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (ν : Measure B) [IsFiniteMeasure ν]

/-- Right averaging over a subgroup lying over `K` commutes with the parameter twist, since
the Iwasawa height is right `K`-invariant. -/
theorem coverRightCompactKernelAverage_parameterTwist (hBK : ∀ k : B, π k ∈ K)
    (a : C(B, ℂ)) (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (y : E) :
    coverRightCompactKernelAverage B ν a (parameterTwist hK π φ lam) y =
      parameterTwist hK π (coverRightCompactKernelAverage B ν a φ) lam y := by
  unfold coverRightCompactKernelAverage parameterTwist
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hheight : hK.heightPower lam (π (y * k)) = hK.heightPower lam (π y) := by
    rw [map_mul]
    unfold IsIwasawaCompact.heightPower
    rw [hK.height_mul_right _ (hBK k)]
  change a k * (φ (y * k) * hK.heightPower lam (π (y * k))) =
    a k * φ (y * k) * hK.heightPower lam (π y)
  rw [hheight, mul_assoc]

/-- A summable majorant of the twisted terms on `x B` allows termwise right averaging of the
Eisenstein series. -/
theorem coverRightCompactKernelAverage_eisensteinSeries (hπ : IsFiniteCentralCovering π)
    (hBK : ∀ k : B, π k ∈ K) {φ : E → ℂ} (hφ : Continuous φ)
    (lam : ComplexCharacterParameter F P) (a : C(B, ℂ)) (x : E)
    {b : ParabolicRationalCosets F p → ℝ} (hb : Summable b)
    (hbound : ∀ (q : ParabolicRationalCosets F p) (k : B),
      ‖parameterTwist hK π φ lam (σ q.out * (x * k))‖ ≤ b q) :
    coverRightCompactKernelAverage B ν a (eisensteinSeries hK π σ φ lam) x =
      eisensteinSeries hK π σ (coverRightCompactKernelAverage B ν a φ) lam x := by
  have hTwist : Continuous (parameterTwist hK π φ lam) :=
    hφ.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  let f (q : ParabolicRationalCosets F p) (k : B) : ℂ :=
    a k * parameterTwist hK π φ lam (σ q.out * (x * k))
  have hf (q : ParabolicRationalCosets F p) : Continuous (f q) :=
    a.continuous.mul (hTwist.comp (continuous_const.mul
      (continuous_const.mul continuous_subtype_val)))
  have hint (q : ParabolicRationalCosets F p) : Integrable (f q) ν :=
    (hf q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have haint : Integrable (fun k => ‖a k‖) ν :=
    a.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm (q : ParabolicRationalCosets F p) (k : B) : ‖f q k‖ ≤ ‖a k‖ * b q := by
    change ‖a k * parameterTwist hK π φ lam (σ q.out * (x * k))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound q k) (norm_nonneg _)
  have hmajorant (q : ParabolicRationalCosets F p) :
      ∫ k, ‖f q k‖ ∂ν ≤ (∫ k, ‖a k‖ ∂ν) * b q := by
    rw [← integral_mul_const]
    exact integral_mono (hint q).norm (haint.mul_const _) (hnorm q)
  have hsum : Summable (fun q => ∫ k, ‖f q k‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun q => integral_nonneg fun k => norm_nonneg _)
      hmajorant (hb.mul_left _)
  have heq (q : ParabolicRationalCosets F p) :
      parameterTwist hK π (coverRightCompactKernelAverage B ν a φ) lam (σ q.out * x) =
        ∫ k, f q k ∂ν := by
    rw [← coverRightCompactKernelAverage_parameterTwist hK B ν hBK]
    unfold coverRightCompactKernelAverage
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [f, mul_assoc]
  unfold eisensteinSeries
  rw [tsum_congr heq, integral_tsum_of_summable_integral_norm hint hsum]
  unfold coverRightCompactKernelAverage
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change a k * (∑' q : ParabolicRationalCosets F p,
      parameterTwist hK π φ lam (σ q.out * (x * k))) =
    ∑' q : ParabolicRationalCosets F p, a k * parameterTwist hK π φ lam (σ q.out * (x * k))
  rw [tsum_mul_left]

/-- A summable majorant of the twisted terms on a ball around every point of `W` makes the
Eisenstein series at `x` holomorphic on `W` in linear coordinates. -/
theorem differentiableOn_eisensteinSeries_of_locally_summable_bound {ψ : E → ℂ} (x : E)
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) {W : Set (Fin n → ℂ)}
    (hbd : ∀ s₀ ∈ W, ∃ ε > 0, ∃ b : ParabolicRationalCosets F p → ℝ, Summable b ∧
      ∀ s ∈ Metric.ball s₀ ε, ∀ q, ‖parameterTwist hK π ψ (e s) (σ q.out * x)‖ ≤ b q) :
    DifferentiableOn ℂ (fun s => eisensteinSeries hK π σ ψ (e s) x) W :=
  Langlands.Analysis.SeveralComplex.differentiableOn_tsum_of_locally_summable_bound
    (fun (q : ParabolicRationalCosets F p) s => parameterTwist hK π ψ (e s) (σ q.out * x))
    (fun _ => (hK.differentiable_heightPower e.toLinearMap _).const_mul _) hbd

end Interchange

section Regular

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} (hπ : IsFiniteCentralCovering π)
  (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N : ℕ}
  (rho : MatrixRepresentation G (Fin N))

include hG hU hπ hσ hjU in
/-- In a regular region depending on `φ`, the Eisenstein series of `φ` at each point of the
covering is holomorphic in the parameter, in every linear coordinate system. -/
theorem exists_regular_differentiableOn_eisensteinSeries {φ : E → ℂ}
    (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (x : E),
      DifferentiableOn ℂ (fun s => eisensteinSeries hK π σ φ (e s) x)
        {s | r.IsRegularParameter hA hT R (e s)} := by
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφinv hφgrowth
  refine ⟨R, fun n e x => differentiableOn_eisensteinSeries_of_locally_summable_bound hK x e
    fun s₀ hs₀ => ?_⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_setOf_isRegularParameter r hA hT hG R e) s₀ hs₀
  obtain ⟨b, hb, hmajorant⟩ := hR {x} isCompact_singleton n e (Metric.closedBall s₀ (ε / 2))
    (isCompact_closedBall s₀ (ε / 2))
    ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
  exact ⟨ε / 2, half_pos hε, b, hb, fun s hs q =>
    hmajorant q x rfl s (Metric.ball_subset_closedBall hs)⟩

include hG hU hπ hσ hjU in
/-- In one regular region depending on `φ`, right averaging over every compact subgroup lying
over `K` commutes with the Eisenstein series of `φ`, and the Eisenstein series of every such
average is holomorphic in the parameter at each point, in every linear coordinate system. -/
theorem exists_regular_compactAverage_eisensteinSeries {φ : E → ℂ}
    (hφc : Continuous φ) (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, (∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
        (ν : Measure B) [IsFiniteMeasure ν], (∀ k : B, π k ∈ K) → ∀ w : C(B, ℂ),
        coverRightCompactKernelAverage B ν w (eisensteinSeries hK π σ φ lam) =
          eisensteinSeries hK π σ (coverRightCompactKernelAverage B ν w φ) lam) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
        (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
        (ν : Measure B) [IsFiniteMeasure ν], (∀ k : B, π k ∈ K) → ∀ (w : C(B, ℂ)) (x : E),
        DifferentiableOn ℂ
          (fun s => eisensteinSeries hK π σ (coverRightCompactKernelAverage B ν w φ) (e s) x)
          {s | r.IsRegularParameter hA hT R (e s)} := by
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφinv hφgrowth
  refine ⟨R, fun lam hlam B _ _ _ ν _ hBK w => funext fun x => ?_,
    fun n e B _ _ _ ν _ hBK w x =>
      differentiableOn_eisensteinSeries_of_locally_summable_bound hK x e fun s₀ hs₀ => ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
    obtain ⟨b, hb, hmajorant⟩ := hR (Set.range fun k : B => x * (k : E))
      (isCompact_range (continuous_const.mul continuous_subtype_val)) n e {e.symm lam}
      isCompact_singleton (by
        rintro s rfl
        simpa only [LinearEquiv.apply_symm_apply] using hlam)
    refine coverRightCompactKernelAverage_eisensteinSeries hK B ν hπ hBK hφc lam w x hb
      fun q k => ?_
    simpa only [LinearEquiv.apply_symm_apply] using
      hmajorant q (x * k) ⟨k, rfl⟩ (e.symm lam) rfl
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_setOf_isRegularParameter r hA hT hG R e) s₀ hs₀
    obtain ⟨b, hb, hmajorant⟩ := hR (Set.range fun k : B => x * (k : E))
      (isCompact_range (continuous_const.mul continuous_subtype_val)) n e
      (Metric.closedBall s₀ (ε / 2)) (isCompact_closedBall s₀ (ε / 2))
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
    refine ⟨ε / 2, half_pos hε, fun q => (∫ k, ‖w k‖ ∂ν) * b q, hb.mul_left _,
      fun s hs q => ?_⟩
    rw [← coverRightCompactKernelAverage_parameterTwist hK B ν hBK]
    unfold coverRightCompactKernelAverage
    refine (norm_integral_le_integral_norm _).trans ?_
    show _ ≤ (∫ k, ‖w k‖ ∂ν) * b q
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun k => norm_nonneg _)
      ((w.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _)
      (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [mul_assoc] using
      hmajorant q (x * k) ⟨k, rfl⟩ s (Metric.ball_subset_closedBall hs)

end Regular

end Langlands.Covering.CentralCover
