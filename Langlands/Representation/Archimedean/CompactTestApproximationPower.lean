import Langlands.Representation.Archimedean.CompactTestApproximation

/-! # Iterated compact averaging errors on smooth tests -/

open Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {ι : Type*} (b : Module.Basis ι ℝ E)

local notation "Test" => ManifoldTestFunction I G

/-- Uniform bounds on the test and on all derivatives up to the given order
in a fixed basis of left-invariant directions. -/
noncomputable def HasUniformInvariantDerivativeBound : ℕ → Test → ℝ → Prop
  | 0, f, B => ∀ g, ‖(f : G → ℂ) g‖ ≤ B
  | n + 1, f, B => (∀ g, ‖(f : G → ℂ) g‖ ≤ B) ∧
      ∀ i, HasUniformInvariantDerivativeBound n (leftInvariantTestDerivative I (b i) f) B

theorem HasUniformInvariantDerivativeBound.value {n : ℕ} {f : Test} {B : ℝ}
    (h : HasUniformInvariantDerivativeBound I b n f B) : ∀ g, ‖(f : G → ℂ) g‖ ≤ B := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem HasUniformInvariantDerivativeBound.mono {n : ℕ} {f : Test} {A B : ℝ}
    (h : HasUniformInvariantDerivativeBound I b n f A) (hle : A ≤ B) :
    HasUniformInvariantDerivativeBound I b n f B := by
  induction n generalizing f with
  | zero => exact fun g ↦ (h g).trans hle
  | succ n ih => exact ⟨fun g ↦ (h.1 g).trans hle, fun i ↦ ih (h.2 i)⟩

variable [Fintype ι]

omit [Group G] [LieGroup I ∞ G] in
private theorem exists_uniform_test_value_bound (f : Test) :
    ∃ B ≥ 0, ∀ g, ‖(f : G → ℂ) g‖ ≤ B := by
  obtain ⟨B, hB⟩ := f.hasCompactSupport.bddAbove_image f.contMDiff.continuous.norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun g ↦ ?_⟩
  by_cases hg : g ∈ tsupport (f : G → ℂ)
  · exact (hB ⟨g, hg, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero]
    exact le_max_right _ _

theorem exists_uniformInvariantDerivativeBound (n : ℕ) (f : Test) :
    ∃ B ≥ 0, HasUniformInvariantDerivativeBound I b n f B := by
  classical
  induction n generalizing f with
  | zero => exact exists_uniform_test_value_bound I f
  | succ n ih =>
    obtain ⟨B, hB, hf⟩ := exists_uniform_test_value_bound I f
    choose C hC h using fun i : ι ↦ ih (leftInvariantTestDerivative I (b i) f)
    let M := B + ∑ i, C i
    have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ hC i
    refine ⟨M, add_nonneg hB hsum, fun g ↦ (hf g).trans (le_add_of_nonneg_right hsum), fun i ↦ ?_⟩
    apply HasUniformInvariantDerivativeBound.mono I b (h i)
    exact (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hB)

variable [FiniteDimensional ℝ E]

private theorem exists_directionalValue_bound_basis :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {f : Test} {B : ℝ}, 0 ≤ B →
      (∀ i g, ‖(leftInvariantTestDerivative I (b i) f : G → ℂ) g‖ ≤ B) →
      ∀ (X : E) (g : G), ‖groupDirectionalValue I X f g‖ ≤ (Q * B) * ‖X‖ := by
  classical
  let c (i : ι) := ‖(b.coord i).toContinuousLinearMap‖
  have hc : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨1 + ∑ i, c i, le_add_of_nonneg_right hc, ?_⟩
  intro f B hB hb X g
  let D : E →L[ℝ] ℂ := mvfderiv I (fun y ↦ (f : G → ℂ) (g * y)) 1
  have hexpand : D X = ∑ i, (b.repr X i) • D (b i) := by
    calc
      D X = D (∑ i, b.repr X i • b i) := congrArg D (b.sum_repr X).symm
      _ = _ := by simp only [map_sum, map_smul]
  change ‖D X‖ ≤ _
  rw [hexpand]
  calc
    _ ≤ ∑ i, ‖(b.repr X i) • D (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, c i * ‖X‖ * B := Finset.sum_le_sum fun i _ ↦ by
      have hcoord : ‖b.repr X i‖ ≤ c i * ‖X‖ := (b.coord i).toContinuousLinearMap.le_opNorm X
      rw [norm_smul]
      exact mul_le_mul hcoord (hb i g) (norm_nonneg _) (by positivity)
    _ = (∑ i, c i) * B * ‖X‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ ((1 + ∑ i, c i) * B) * ‖X‖ := by gcongr; exact le_add_of_nonneg_left zero_le_one

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν]

/-- Iterating the averaging remainder preserves support in a closed left-stable
set. -/
theorem tsupport_compactLeftAverageTestOp_remainder_pow_subset
    {C : Set G} (hC : IsClosed C) (hstable : ∀ (k : K) {g}, g ∈ C → (k : G) * g ∈ C)
    (a : C(K, ℂ)) (f : Test) (hf : tsupport (f : G → ℂ) ⊆ C) (s : ℕ) :
    tsupport ((((1 - compactLeftAverageTestOp I ν a) ^ s) f : Test) : G → ℂ) ⊆ C := by
  induction s with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hf
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact tsupport_compactLeftAverageTestOp_remainder_subset I ν hC hstable a _ ih

/-- Iterating the first-order remainder bound improves the rate by one power
of `n + 1` for each application. -/
theorem exists_compactLeftAverageTestOp_remainder_pow_bound
    {C : Set G} (hC : IsCompact C) (hstable : ∀ (k : K) {g}, g ∈ C → (k : G) * g ∈ C)
    (a : ℕ → C(K, ℂ)) (ha : ∀ n k, a n k = (↑‖a n k‖ : ℂ))
    (hmass : ∀ n, (∫ k, ‖a n k‖ ∂ν) = 1)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (htail : ∀ (n : ℕ) (k : K), (k : G) ∉ identityChartBall I (r / ((n : ℝ) + 1)) →
      ‖a n k‖ ≤ D / ((n : ℝ) + 1))
    (s : ℕ) (f : Test) (hf : tsupport (f : G → ℂ) ⊆ C) :
    ∃ B ≥ 0, ∀ (n : ℕ) (g : G),
      ‖((((1 - compactLeftAverageTestOp I ν (a n)) ^ s) f : Test) : G → ℂ) g‖ ≤ B / ((n : ℝ) + 1) ^ s := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := Module.finBasis ℝ E
  obtain ⟨M, hM, hstep⟩ :=
    exists_compactLeftAverageTestOp_remainder_bound I ν hC hstable a ha hmass hr hD htail
  obtain ⟨Q, hQ, hdir⟩ := exists_directionalValue_bound_basis (G := G) I b
  let A (n : ℕ) : Module.End ℂ Test := 1 - compactLeftAverageTestOp I ν (a n)
  let c (n : ℕ) := M * Q / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 ≤ c n := div_nonneg (mul_nonneg hM (zero_le_one.trans hQ)) (by positivity)
  have hsupp (n : ℕ) (p : Test) (hp : tsupport (p : G → ℂ) ⊆ C) :
      tsupport (A n p : G → ℂ) ⊆ C :=
    tsupport_compactLeftAverageTestOp_remainder_subset I ν hC.isClosed hstable (a n) p hp
  have hcomm (n : ℕ) (i : Fin (Module.finrank ℝ E)) (p : Test) :
      leftInvariantTestDerivative I (b i) (A n p) = A n (leftInvariantTestDerivative I (b i) p) := by
    simp only [A, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      compactLeftAverageTestOp_apply, leftInvariantTestDerivative_leftAverage]
  have hvalue (n t : ℕ) (p : Test) (hp : tsupport (p : G → ℂ) ⊆ C) {B : ℝ} (hB : 0 ≤ B)
      (hb : HasUniformInvariantDerivativeBound I b (t + 1) p B) :
      ∀ g, ‖(A n p : G → ℂ) g‖ ≤ c n * B := by
    intro g
    have hp₀ (x : G) : ‖(p : G → ℂ) x‖ ≤ Q * B :=
      (hb.1 x).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hB)
    have hp₁ := hdir hB fun i ↦ (hb.2 i).value I b
    have h := hstep n p hp (mul_nonneg (zero_le_one.trans hQ) hB) hp₀ hp₁ g
    change ‖(A n p : G → ℂ) g‖ ≤ _ at h
    exact h.trans_eq (by dsimp [c]; ring)
  have step (n t : ℕ) (p : Test) (hp : tsupport (p : G → ℂ) ⊆ C) {B : ℝ} (hB : 0 ≤ B)
      (hb : HasUniformInvariantDerivativeBound I b (t + 1) p B) :
      HasUniformInvariantDerivativeBound I b t (A n p) (c n * B) := by
    induction t generalizing p with
    | zero => exact hvalue n 0 p hp hB hb
    | succ t ih =>
      refine ⟨hvalue n (t + 1) p hp hB hb, fun i ↦ ?_⟩
      rw [hcomm]
      exact ih _ ((tsupport_leftInvariantTestDerivative_subset I (b i) p).trans hp) (hb.2 i)
  have iterate (n t : ℕ) (p : Test) (hp : tsupport (p : G → ℂ) ⊆ C) {B : ℝ} (hB : 0 ≤ B)
      (hb : HasUniformInvariantDerivativeBound I b t p B) :
      ∀ g, ‖((A n ^ t) p : G → ℂ) g‖ ≤ c n ^ t * B := by
    induction t generalizing p B with
    | zero => simpa only [pow_zero, Module.End.one_apply, one_mul] using hb.value I b
    | succ t ih =>
      simpa only [pow_succ, Module.End.mul_apply, mul_assoc] using
        ih (A n p) (hsupp n p hp) (mul_nonneg (hc n) hB) (step n t p hp hB hb)
  obtain ⟨B, hB, hfb⟩ := exists_uniformInvariantDerivativeBound I b s f
  refine ⟨(M * Q) ^ s * B, mul_nonneg (pow_nonneg (mul_nonneg hM (zero_le_one.trans hQ)) _) hB,
    fun n g ↦ ?_⟩
  exact (iterate n s f hf hB hfb g).trans_eq (by dsimp [c]; rw [div_pow]; ring)

end Langlands.Archimedean
