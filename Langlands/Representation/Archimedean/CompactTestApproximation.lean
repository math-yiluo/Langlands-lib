import Langlands.Geometry.Manifold.IdentityChartTranslationBound
import Langlands.Representation.Archimedean.CompactAverageTestDerivative

/-! # A first-order estimate for compact left averaging -/

open Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]

local notation "Test" => ManifoldTestFunction I G
local notation "e" => extChartAt I (1 : G)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G] in
private theorem integrable_leftAverage_test (a : C(K, ℂ)) (f : Test) (g : G) :
    Integrable (fun k : K ↦ a k * (f : G → ℂ) ((k : G)⁻¹ * g)) ν := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (a.continuous.mul (f.contMDiff.continuous.comp
    (continuous_subtype_val.inv.mul continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Left averaging by a fixed compact weight, as an endomorphism of the test
space. -/
noncomputable def compactLeftAverageTestOp (a : C(K, ℂ)) : Module.End ℂ Test where
  toFun f := leftAverageManifoldTest I ν f a
  map_add' f q := Subtype.ext (funext fun g ↦ by
    change (leftAverageManifoldTest I ν (f + q) a : G → ℂ) g =
      (leftAverageManifoldTest I ν f a : G → ℂ) g + (leftAverageManifoldTest I ν q a : G → ℂ) g
    simp only [leftAverageManifoldTest_apply]
    change (∫ k, a k * ((f : G → ℂ) ((k : G)⁻¹ * g) + (q : G → ℂ) ((k : G)⁻¹ * g)) ∂ν) = _
    simp_rw [mul_add]
    exact integral_add (integrable_leftAverage_test I ν a f g) (integrable_leftAverage_test I ν a q g))
  map_smul' c f := Subtype.ext (funext fun g ↦ by
    change (leftAverageManifoldTest I ν (c • f) a : G → ℂ) g =
      c * (leftAverageManifoldTest I ν f a : G → ℂ) g
    simp only [leftAverageManifoldTest_apply]
    change (∫ k, a k * (c * (f : G → ℂ) ((k : G)⁻¹ * g)) ∂ν) = _
    simp_rw [mul_left_comm (a _)]
    exact integral_const_mul _ _)

@[simp]
theorem compactLeftAverageTestOp_apply (a : C(K, ℂ)) (f : Test) :
    compactLeftAverageTestOp I ν a f = leftAverageManifoldTest I ν f a := rfl

variable [CompleteSpace E] in
theorem leftInvariantTestDerivative_commute_leftAverage (a : C(K, ℂ)) (X : GroupLieAlgebra I G) :
    Commute (leftInvariantTestDerivative I X) (compactLeftAverageTestOp I ν a) := by
  apply LinearMap.ext
  exact fun f ↦ leftInvariantTestDerivative_leftAverage I ν X f a

/-- Subtracting a compact left average preserves support inside a closed
left-stable set. -/
theorem tsupport_compactLeftAverageTestOp_remainder_subset {C : Set G} (hC : IsClosed C)
    (hstable : ∀ (k : K) {g}, g ∈ C → (k : G) * g ∈ C)
    (a : C(K, ℂ)) (f : Test) (hf : tsupport (f : G → ℂ) ⊆ C) :
    tsupport (((1 - compactLeftAverageTestOp I ν a) f : Test) : G → ℂ) ⊆ C := by
  apply closure_minimal _ hC
  intro g hg
  by_contra hn
  have hf0 : (f : G → ℂ) g = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hf h))
  have hb0 : (leftAverageManifoldTest I ν f a : G → ℂ) g = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦
      hn (tsupport_leftAverageManifoldTest_subset I ν hC hstable f hf a h))
  exact hg (by change (f : G → ℂ) g - (leftAverageManifoldTest I ν f a : G → ℂ) g = 0; rw [hf0, hb0, sub_zero])

variable [IsProbabilityMeasure ν]

/-- The first-order error of averaging against unit-mass weights with a
reciprocal tail outside shrinking chart balls is uniformly reciprocal on
tests supported in a fixed compact left-stable set. -/
theorem exists_compactLeftAverageTestOp_remainder_bound
    {C : Set G} (hC : IsCompact C) (hstable : ∀ (k : K) {g}, g ∈ C → (k : G) * g ∈ C)
    (a : ℕ → C(K, ℂ)) (ha : ∀ n k, a n k = (↑‖a n k‖ : ℂ))
    (hmass : ∀ n, (∫ k, ‖a n k‖ ∂ν) = 1)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (htail : ∀ (n : ℕ) (k : K), (k : G) ∉ identityChartBall I (r / ((n : ℝ) + 1)) →
      ‖a n k‖ ≤ D / ((n : ℝ) + 1)) :
    ∃ M ≥ 0, ∀ (n : ℕ) (f : Test), tsupport (f : G → ℂ) ⊆ C →
      ∀ {B : ℝ}, 0 ≤ B → (∀ g, ‖(f : G → ℂ) g‖ ≤ B) →
      (∀ (X : E) (g : G), ‖groupDirectionalValue I X f g‖ ≤ B * ‖X‖) →
      ∀ g, ‖(((1 - compactLeftAverageTestOp I ν (a n)) f : Test) : G → ℂ) g‖ ≤
        M * B / ((n : ℝ) + 1) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨ρ, L, hρ, hL, hchart⟩ := exists_identityChartBall_leftTranslate_bound I hC
  let N := L * r + 2 * r / ρ
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨N + 2 * D, by positivity, ?_⟩
  intro n f hf B hB hval hder g
  let u := (n : ℝ) + 1
  have hu : 0 < u := by dsimp [u]; positivity
  by_cases hg : g ∈ C
  · have hsmall (k : K) (hk : (k : G) ∈ identityChartBall I (r / u)) :
        ‖(f : G → ℂ) g - (f : G → ℂ) ((k : G)⁻¹ * g)‖ ≤ N * B / u := by
      by_cases hk' : (k : G) ∈ identityChartBall I ρ
      · have hkdist : ‖e (k : G) - e 1‖ ≤ r / u :=
          le_of_lt (by simpa only [dist_eq_norm] using (show dist (e (k : G)) (e 1) < r / u from hk.2))
        rw [norm_sub_rev]
        calc
          _ ≤ L * B * ‖e (k : G) - e 1‖ := hchart f.contMDiff hB hder g hg (k : G) hk'
          _ ≤ L * B * (r / u) := mul_le_mul_of_nonneg_left hkdist (mul_nonneg hL hB)
          _ = (L * r) * B / u := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ ≤ N * B / u := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ hB) hu.le
            exact le_add_of_nonneg_right (by positivity : 0 ≤ 2 * r / ρ)
      · have hnρ : ρ ≤ dist (e (k : G)) (e 1) :=
          le_of_not_gt fun h ↦ hk' ⟨hk.1, h⟩
        have hρu : ρ * u ≤ r :=
          (le_div_iff₀ hu).mp (hnρ.trans (show dist (e (k : G)) (e 1) < r / u from hk.2).le)
        have hscale : (1 : ℝ) ≤ (r / ρ) / u := by
          rw [div_div]
          exact (one_le_div (mul_pos hρ hu)).mpr hρu
        calc
          _ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hval g) (hval _))
          _ = 1 * (2 * B) := by ring
          _ ≤ ((r / ρ) / u) * (2 * B) := mul_le_mul_of_nonneg_right hscale (by positivity)
          _ = (2 * r / ρ) * B / u := by simp only [div_eq_mul_inv]; ring
          _ ≤ N * B / u := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ hB) hu.le
            exact le_add_of_nonneg_left (mul_nonneg hL hr.le)
    have hpoint (k : K) : ‖a n k * ((f : G → ℂ) g - (f : G → ℂ) ((k : G)⁻¹ * g))‖ ≤
        (N * B / u) * ‖a n k‖ + 2 * D * B / u := by
      rw [norm_mul, mul_comm ‖a n k‖]
      by_cases hk : (k : G) ∈ identityChartBall I (r / u)
      · exact (mul_le_mul_of_nonneg_right (hsmall k hk) (norm_nonneg _)).trans
          (le_add_of_nonneg_right (by positivity))
      · have hdiff : ‖(f : G → ℂ) g - (f : G → ℂ) ((k : G)⁻¹ * g)‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans (by linarith [hval g, hval ((k : G)⁻¹ * g)])
        calc
          _ ≤ 2 * B * (D / u) := mul_le_mul hdiff (htail n k hk) (norm_nonneg _) (by positivity)
          _ = 2 * D * B / u := by ring
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    let p : K → ℂ := fun k ↦ a n k * ((f : G → ℂ) g - (f : G → ℂ) ((k : G)⁻¹ * g))
    have hp : Continuous p := (a n).continuous.mul (continuous_const.sub
      (f.contMDiff.continuous.comp (continuous_subtype_val.inv.mul continuous_const)))
    have hi : Integrable p ν := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hia : Integrable (a n) ν := (a n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have ha₁ : (∫ k, a n k ∂ν) = 1 := calc
      _ = ∫ k, (↑‖a n k‖ : ℂ) ∂ν := integral_congr_ae (Filter.Eventually.of_forall (ha n))
      _ = (↑(∫ k, ‖a n k‖ ∂ν) : ℂ) := Complex.ofRealCLM.integral_comp_comm hia.norm
      _ = _ := by rw [hmass n, Complex.ofReal_one]
    have heq : (∫ k, p k ∂ν) = (f : G → ℂ) g - (leftAverageManifoldTest I ν f (a n) : G → ℂ) g := by
      simp only [p, mul_sub, leftAverageManifoldTest_apply]
      rw [integral_sub (hia.mul_const _) (integrable_leftAverage_test I ν (a n) f g),
        integral_mul_const, ha₁, one_mul]
    change ‖(f : G → ℂ) g - (leftAverageManifoldTest I ν f (a n) : G → ℂ) g‖ ≤
      (N + 2 * D) * B / u
    rw [← heq]
    calc
      ‖∫ k, p k ∂ν‖ ≤ ∫ k, ‖p k‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ k : K, (N * B / u) * ‖a n k‖ + 2 * D * B / u ∂ν :=
        integral_mono hi.norm ((hia.norm.const_mul _).add (integrable_const _)) hpoint
      _ = _ := by
        rw [integral_add (hia.norm.const_mul _) (integrable_const _), integral_const_mul, hmass n,
          integral_const, probReal_univ, one_smul, mul_one]
        ring
  · have hf0 : (f : G → ℂ) g = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hg (hf h)
    have hb0 : (leftAverageManifoldTest I ν f (a n) : G → ℂ) g = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hg (tsupport_leftAverageManifoldTest_subset I ν hC.isClosed hstable f hf (a n) h)
    change ‖(f : G → ℂ) g - (leftAverageManifoldTest I ν f (a n) : G → ℂ) g‖ ≤
      (N + 2 * D) * B / u
    rw [hf0, hb0, sub_zero, norm_zero]
    positivity

end Langlands.Archimedean
