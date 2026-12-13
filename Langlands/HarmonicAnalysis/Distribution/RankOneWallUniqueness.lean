import Langlands.HarmonicAnalysis.Distribution.RankOneWallJets

/-! # Uniqueness of extension across the rank-one wall -/

set_option autoImplicit false
noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Opens Z} {V : Opens ℝ}

local notation "W" => productTestDomain U V
local notation "Tests" => 𝓓(W, ℝ)
local notation "dQ" => TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) ((0 : Z), (1 : ℝ))
local notation "N" => normalCoordinatePowerTest
local notation "R" => rankOneRadialTransposeTest

/-- The non-radial terms preserve test supports and commute with all powers of `q`. -/
def IsRankOneTangentialTestOperator (B : Tests →L[ℝ] Tests) : Prop :=
  (∀ f, tsupport (B f) ⊆ tsupport f) ∧ (∀ n f, B (N n f) = N n (B f))

omit [FiniteDimensional ℝ Z] in
private theorem support_deriv (f : Tests) : tsupport (dQ f) ⊆ tsupport f := by
  rw [show (dQ f : Z × ℝ → ℝ) = fun x => fderiv ℝ f x (0, 1) from
    funext (lineDerivCLM_smoothTest_apply _ _)]
  exact tsupport_fderiv_apply_subset ℝ _

omit [FiniteDimensional ℝ Z] in
private theorem support_smul (c : ℝ) (g : Tests) : tsupport (c • g : Tests) ⊆ tsupport g := by
  change tsupport (c • (g : Z × ℝ → ℝ)) ⊆ _
  exact tsupport_smul_subset_right (fun _ : Z × ℝ => c) g

omit [FiniteDimensional ℝ Z] in
private theorem support_add (g h : Tests) :
    tsupport (g + h : Tests) ⊆ tsupport g ∪ tsupport h := by
  change tsupport ((g : Z × ℝ → ℝ) + (h : Z × ℝ → ℝ)) ⊆ _
  exact tsupport_add _ _

theorem tsupport_rankOneRadialTransposeTest (f : Tests) : tsupport (R f) ⊆ tsupport f := by
  have hm (g : Tests) : tsupport (N 1 g) ⊆ tsupport g := by
    rw [show (N 1 g : Z × ℝ → ℝ) = fun x => g x * x.2 ^ 1 from
      funext (normalCoordinatePowerTest_apply _ _)]
    exact tsupport_mul_subset_left
  simp only [rankOneRadialTransposeTest, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  refine (support_add _ _).trans (union_subset ((support_smul _ _).trans ?_)
    ((support_smul _ _).trans (support_deriv f)))
  exact (hm _).trans ((support_deriv _).trans (support_deriv f))

private theorem high_power_on_compact (T : 𝓓'(W, ℂ))
    (hs : Distribution.IsVanishingOn T {x : Z × ℝ | x.2 ≠ 0})
    {K : Compacts (Z × ℝ)} (hK : (K : Set (Z × ℝ)) ⊆ W)
    (f : Tests) (hf : tsupport f ⊆ K) :
    T (N (smoothDistributionCompactOrder T hK + 1) f) = 0 := by
  let n := smoothDistributionCompactOrder T hK
  let g := N (n+1) f
  have hg : tsupport g ⊆ K := by
    rw [show (g : Z × ℝ → ℝ) = fun x => f x * x.2 ^ (n + 1) from
      funext (normalCoordinatePowerTest_apply _ _)]
    exact tsupport_mul_subset_left.trans hf
  let fc : 𝓓_{K}(Z × ℝ, ℝ) := ContDiffMapSupportedIn.of_support_subset g.contDiff
    ((subset_tsupport (⇑g)).trans hg)
  change T (TestFunction.ofSupportedIn hK fc) = 0
  apply distribution_eq_zero_of_transverseProductJet T hs hK fc
  intro z i hi v
  change iteratedFDeriv ℝ i (N (n + 1) f) (z, 0) (fun j => (0, v j)) = 0
  rw [← transverseProductJetCLM_apply, transverseProductJetCLM_normalCoordinatePowerTest_succ n i hi]
  rfl

/-- No distribution supported on the wall satisfies the radial eigen-equation
on all tests divisible by the normal coordinate, except the zero distribution. -/
theorem eq_zero_of_rankOneWallEigen {B : Tests →L[ℝ] Tests} (hB : IsRankOneTangentialTestOperator B)
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (T : 𝓓'(W, ℂ))
    (hs : Distribution.IsVanishingOn T {x : Z × ℝ | x.2 ≠ 0})
    (he : ∀ f : Tests, T (k • R (N 1 f) + B (N 1 f)) = ev * T (N 1 f)) : T = 0 := by
  apply DFunLike.ext
  intro f
  let K : Compacts (Z × ℝ) := ⟨tsupport f, f.hasCompactSupport⟩
  have hK : (K : Set (Z × ℝ)) ⊆ W := f.tsupport_subset
  let kill (n : ℕ) := ∀ g : Tests, tsupport g ⊆ K → T (N n g) = 0
  have down (n : ℕ) (h : kill (n + 1)) : kill n := by
    intro g hg
    have hq : N 1 (N n g) = N (n+1) g := by
      ext x
      simp [pow_succ, mul_assoc]
    have he' := he (N n g)
    rw [hq, rankOneRadialTransposeTest_power_succ, hB.2, h g hg, mul_zero] at he'
    have hsum : tsupport (R g + (8 * ((n : ℝ) + 1)) • dQ g : Tests) ⊆ K :=
      (support_add _ _).trans (union_subset (tsupport_rankOneRadialTransposeTest g)
        ((support_smul _ _).trans (support_deriv g)) |>.trans hg)
    rw [map_add, map_smul, map_add, h _ hsum, h _ ((hB.1 g).trans hg), add_zero, add_zero, map_smul] at he'
    have hpos : 0 < ((n : ℝ) + 1) * (4 * n + 2) := by positivity
    exact (smul_eq_zero.mp ((smul_eq_zero.mp he').resolve_left hk)).resolve_left hpos.ne'
  have descend (n : ℕ) (hn : kill n) : kill 0 := by
    induction n with
    | zero => exact hn
    | succ i ih => exact ih (down i hn)
  have hzero := descend _ (high_power_on_compact T hs hK) f (Subset.rfl)
  rw [show N 0 f = f by ext x; simp] at hzero
  exact hzero

/-- To identify an eigen-distribution with a proposed extension from the two
open sides, it suffices to check the equation for that extension on `q` times tests. -/
theorem eq_of_rankOneWallEigen {B : Tests →L[ℝ] Tests} (hB : IsRankOneTangentialTestOperator B)
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S T : 𝓓'(W, ℂ))
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} → S f = T f)
    (hS : ∀ f : Tests, S (k • R f + B f) = ev * S f)
    (hT : ∀ f : Tests, T (k • R (N 1 f) + B (N 1 f)) = ev * T (N 1 f)) : S = T := by
  apply sub_eq_zero.mp
  apply eq_zero_of_rankOneWallEigen hB hk ev
  · intro f hf
    exact sub_eq_zero.mpr (hs f hf)
  · intro f
    rw [sub_apply, hS, hT, sub_apply, mul_sub]

/-- A locally integrable density representing a solution off the wall extends
across it if its weak equation holds on tests divisible by the normal coordinate. -/
theorem eq_integral_of_rankOneWallEigen [MeasurableSpace Z] [BorelSpace Z]
    {B : Tests →L[ℝ] Tests} (hB : IsRankOneTangentialTestOperator B)
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(W, ℂ)) {μ : Measure (Z × ℝ)}
    {θ : Z × ℝ → ℂ} (hθ : LocallyIntegrableOn θ W μ)
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} →
      S f = ∫ x, (f x : ℂ) * θ x ∂μ)
    (hS : ∀ f : Tests, S (k • R f + B f) = ev * S f)
    (he : ∀ f : Tests, (∫ x, (((k • R (N 1 f) + B (N 1 f) : Tests) x : ℂ)) * θ x ∂μ) =
      ev * ∫ x, (N 1 f x : ℂ) * θ x ∂μ) (g : Tests) : S g = ∫ x, (g x : ℂ) * θ x ∂μ := by
  let T : 𝓓'(W, ℂ) := Distribution.ofFun W θ μ ⊤
  have ht (f : Tests) : T f = ∫ x, (f x : ℂ) * θ x ∂μ := by
    simp only [T, Distribution.ofFun_apply hθ, Complex.real_smul]
  rw [eq_of_rankOneWallEigen hB hk ev S T (fun f hf => (hs f hf).trans (ht f).symm) hS
    (fun f => by rw [ht, he, ht]), ht]

end Langlands.HarmonicAnalysis
