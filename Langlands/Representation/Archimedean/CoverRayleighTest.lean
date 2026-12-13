import Langlands.Representation.Archimedean.CoverJacquetFrobeniusDerivativeFactor
import Langlands.Representation.Archimedean.CoverJacquetFrobeniusExtension
import Langlands.Representation.Archimedean.CoverRayleighSystem

/-! # Translated Frobenius tests in compact Haar square norm -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem inner_toLp_eq {K W : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [SecondCountableTopologyEither K W]
    (ν : Measure K) [IsFiniteMeasure ν] (x y : C(K, W)) :
    ⟪ContinuousMap.toLp 2 ν ℂ x, ContinuousMap.toLp 2 ν ℂ y⟫_ℂ =
      ∫ k, ⟪x k, y k⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν x,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν y] with k hx hy
  rw [hx, hy]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]
local notation "K" => R.coverMaximalCompact p
local notation "W" => d.inducing.Space
local notation "τ" => d.inducing.action
local notation "H" => Lp W 2 ν
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "c" => d.frobeniusCompactTest ν μ
local notation "J" => ContinuousMap.toLp (E := W) 2 ν ℂ
omit [MeasurableSpace E] [BorelSpace E]
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)] in
private theorem continuous_inducedValue {ξ : P.ComplexDual} (F : P.inducedSmooth p τ ξ) :
    Continuous F.val := by
  obtain ⟨D, hD, hc, _⟩ := F.property.1
  rw [← hD]
  exact hc []

/-- The compact Frobenius test in the Hilbert space of Haar square classes. -/
def rayleighTest : V →ₗ[ℂ] H := (J).toLinearMap.comp c

/-- The compact-finite adjoint applied to the Frobenius section. -/
def rayleighNormal : Module.End ℂ V :=
  (d.frobeniusAdjoint ν μ hP).comp (d.frobeniusCompactFinite ν μ hP)

local notation "L" => d.rayleighTest ν μ
local notation "T" => d.rayleighNormal ν μ hP
local notation "F" => d.frobeniusSectionAt ν μ hP
local notation "A" => P.inducedSmoothTranslateCompact p

theorem inner_rayleighNormal (u v : V) : ⟪j (T u), j v⟫_ℂ = ⟪L u, L v⟫_ℂ := by
  change ⟪j (d.frobeniusAdjoint ν μ hP (d.frobeniusCompactFinite ν μ hP u)), j v⟫_ℂ =
    ⟪J (c u), J (c v)⟫_ℂ
  rw [d.inner_frobeniusAdjoint, inner_toLp_eq]
  simp only [d.frobeniusCompactFinite_apply, d.frobeniusCompactTest_apply]

private theorem norm_translate_zero (hR : R.IsInnerType) (g : E) (v : V) :
    ‖J (A (F 0 v) g)‖ = ‖L v‖ := by
  have h := P.coverCompactHermitianPairing_translate p hp ν hR τ d.inducing_unitary
    0 (F 0 v) (F (P.hermitianDualExponent 0) v) (d.continuous_inducedValue _)
      (d.continuous_inducedValue _) g⁻¹
  have he : P.hermitianDualExponent 0 = 0 := by
    apply LinearMap.ext
    intro x
    change -(starRingEnd ℂ) 0 = (0 : ℂ)
    simp
  unfold ParabolicPair.coverCompactHermitianPairing at h
  rw [he] at h
  simp only [d.frobeniusSectionAt_compact] at h
  change ‖J (A (F 0 v) g)‖ = ‖J (c v)‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    inner_toLp_eq, inner_toLp_eq]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) h

/-- On any fixed translate the test at an arbitrary parameter is bounded
by the original compact test, uniformly over compact-finite vectors. -/
theorem exists_norm_rayleighTest_translate_le (hR : R.IsInnerType) (ξ : P.ComplexDual) (g : E) :
    ∃ C : ℝ, ∀ v, ‖J (A (F ξ v) g)‖ ^ 2 ≤ C * ‖L v‖ ^ 2 := by
  let w (k : K) := Complex.exp (-(ξ (P.coverSplitCoordinate p hp hP (g⁻¹ * (k : E)))))
  have hw : Continuous w := by
    have hs : Continuous (P.coverSplitCoordinate p hp hP) :=
      continuous_fst.comp (continuous_snd.comp (P.coverKANHomeomorph p hp hP).symm.continuous)
    exact Complex.continuous_exp.comp (((P.complexDualToRealCLM ξ).continuous.comp
      (hs.comp (continuous_const.mul continuous_subtype_val))).neg)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨C ^ 2, fun v => ?_⟩
  have hb : ‖J (A (F ξ v) g)‖ ≤ C * ‖J (A (F 0 v) g)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (A (F ξ v) g),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (A (F 0 v) g)] with k h₁ h₂
    rw [h₁, h₂]
    have he : A (F ξ v) g k = w k • A (F 0 v) g k := by
      change (F ξ v).val _ = _ • (F 0 v).val _
      rw [d.frobeniusSectionAt_apply, d.frobeniusSectionAt_apply, smul_smul]
      have hzero (X : P.splitPart) : (0 : P.ComplexDual) X = 0 := rfl
      simp only [w, hzero, zero_add, ← Complex.exp_add, neg_add]
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_right (hC k (Set.mem_univ _)) (norm_nonneg _)
  rw [d.norm_translate_zero ν μ hP hR g v] at hb
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private local instance : InnerProductSpace ℝ π.Space := InnerProductSpace.rclikeToReal ℂ _

theorem hasWeakRayleighTranslates_test (hR : R.IsInnerType)
    {n : ℕ} {Y : Module.Basis (Fin n) ℝ R.lieAlgebra} {s : Fin n → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s) :
    letI := InnerProductSpace.rclikeToReal ℂ H
    HasWeakRayleighTranslates Y (R.coverRayleighSystem p hp π Y)
      ((L).restrictScalars ℝ) ((T).restrictScalars ℝ) := by
  apply R.hasWeakRayleighTranslates_of_pairing p hp π hY L T
  intro g
  obtain ⟨C, hC⟩ := d.exists_norm_rayleighTest_translate_le ν μ hP hR d.normalizedExponent g
  refine ⟨C, fun v => ⟨J (A (F d.normalizedExponent v) g), hC v, fun u => ?_⟩⟩
  change ⟪j (d.frobeniusAdjoint ν μ hP (d.frobeniusCompactFinite ν μ hP u)), π.action g (j v)⟫_ℂ =
    ⟪J (c u), J (A (F d.normalizedExponent v) g)⟫_ℂ
  rw [← d.integral_inner_frobeniusSectionAt_translate ν μ hP hR, inner_toLp_eq]
  simp only [frobeniusTranslatedPairing, d.frobeniusCompactFinite_apply,
    d.frobeniusCompactTest_apply]
  rfl

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
