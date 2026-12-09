import Langlands.Analysis.LocallyConvexWeakIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Averages of representations of compact groups against continuous functions -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Topology Filter Matrix

namespace Langlands.Analysis

section Translation

variable {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul K] {μ : Measure K}
  [μ.IsMulLeftInvariant]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- For a left-invariant measure `μ`, left translation does not change weak integrals: `k ↦ F (h *
k)` has weak integral `v` if and only if `F` does. -/
theorem hasWeakIntegral_comp_mul_left_iff {F : K → E} {v : E} (h : K) :
    HasWeakIntegral μ (fun k => F (h * k)) v ↔ HasWeakIntegral μ F v := by
  constructor
  · intro hF ℓ
    have h1 := (hF ℓ).1.comp_mul_left h⁻¹
    refine ⟨by simpa only [mul_inv_cancel_left] using h1, ?_⟩
    rw [(hF ℓ).2]
    exact integral_mul_left_eq_self (fun k => ℓ (F k)) h
  · intro hF ℓ
    refine ⟨(hF ℓ).1.comp_mul_left h, ?_⟩
    rw [(hF ℓ).2]
    exact (integral_mul_left_eq_self (fun k => ℓ (F k)) h).symm

end Translation

section Orbit

variable {K : Type*} [Group K] [TopologicalSpace K]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

theorem continuous_orbit {σ : K →* (V →L[ℂ] V)} (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (w : V) : Continuous fun k => σ k w :=
  hσ.comp (continuous_id.prodMk continuous_const)

/-- `v` is `σ`-finite: its orbit spans a finite-dimensional subspace. -/
def IsOrbitFinite (σ : K →* (V →L[ℂ] V)) (v : V) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => σ k v))

/-- The linear maps `T : (Fin d → ℂ) → V` intertwining the matrix representation `τ` with `σ`. -/
def intertwinersOf (σ : K →* (V →L[ℂ] V)) (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] V) where
  carrier := {T | ∀ (k : K) (x : Fin d → ℂ), T (τ k *ᵥ x) = σ k (T x)}
  zero_mem' := by
    intro k x
    simp
  add_mem' {S T} hS hT := by
    intro k x
    simp [hS k x, hT k x]
  smul_mem' c T hT := by
    intro k x
    simp [hT k x]

omit [TopologicalSpace K] in
theorem mem_intertwinersOf {σ : K →* (V →L[ℂ] V)} {d : ℕ} {τ : K →* Matrix (Fin d) (Fin d) ℂ}
    {T : (Fin d → ℂ) →ₗ[ℂ] V} :
    T ∈ intertwinersOf σ d τ ↔ ∀ (k : K) (x : Fin d → ℂ), T (τ k *ᵥ x) = σ k (T x) :=
  Iff.rfl

end Orbit

section MatrixWeight

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The coefficient weight `k ↦ (τ k⁻¹ *ᵥ y) i` of a continuous matrix representation `τ`. -/
def matrixCoeffWeight {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (i : Fin d) : (Fin d → ℂ) →ₗ[ℂ] C(K, ℂ) where
  toFun y := ⟨fun k => (τ k⁻¹ *ᵥ y) i,
    (continuous_apply i).comp ((hτ.comp continuous_inv).matrix_mulVec continuous_const)⟩
  map_add' y₁ y₂ := by
    ext k
    simp [Matrix.mulVec_add]
  map_smul' a y := by
    ext k
    simp [Matrix.mulVec_smul]

@[simp] theorem matrixCoeffWeight_apply {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)
    (hτ : Continuous τ) (i : Fin d) (y : Fin d → ℂ) (k : K) :
    matrixCoeffWeight τ hτ i y k = (τ k⁻¹ *ᵥ y) i :=
  rfl

end MatrixWeight

section LeftFinite

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The left translates of a continuous function on `K` span a finite-dimensional space. -/
def IsLeftFinite (c : C(K, ℂ)) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun h : K => c.comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩))

/-- The left translates `k ↦ c (h⁻¹ k)` of a continuous function. -/
private def leftTranslates (c : C(K, ℂ)) : Submodule ℂ C(K, ℂ) :=
  Submodule.span ℂ
    (Set.range fun h : K => c.comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩)

private theorem isLeftFinite_iff (c : C(K, ℂ)) :
    IsLeftFinite c ↔ FiniteDimensional ℂ (leftTranslates c) :=
  Iff.rfl

theorem IsLeftFinite.mul {c₁ c₂ : C(K, ℂ)} (h₁ : IsLeftFinite c₁) (h₂ : IsLeftFinite c₂) :
    IsLeftFinite (c₁ * c₂) := by
  rw [isLeftFinite_iff] at *
  have hle : leftTranslates (c₁ * c₂) ≤ leftTranslates c₁ * leftTranslates c₂ := by
    rw [leftTranslates, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    dsimp only
    rw [ContinuousMap.mul_comp]
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨h, rfl⟩)
      (Submodule.subset_span ⟨h, rfl⟩)
  have hfg : (leftTranslates c₁ * leftTranslates c₂).FG :=
    Submodule.FG.mul ((Submodule.fg_iff_finiteDimensional _).2 h₁)
      ((Submodule.fg_iff_finiteDimensional _).2 h₂)
  have := (Submodule.fg_iff_finiteDimensional _).1 hfg
  exact Submodule.finiteDimensional_of_le hle

theorem IsLeftFinite.add {c₁ c₂ : C(K, ℂ)} (h₁ : IsLeftFinite c₁) (h₂ : IsLeftFinite c₂) :
    IsLeftFinite (c₁ + c₂) := by
  rw [isLeftFinite_iff] at *
  have hle : leftTranslates (c₁ + c₂) ≤ leftTranslates c₁ ⊔ leftTranslates c₂ := by
    rw [leftTranslates, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    dsimp only
    rw [ContinuousMap.add_comp]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨h, rfl⟩) (Submodule.subset_span ⟨h, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

theorem isLeftFinite_algebraMap (a : ℂ) : IsLeftFinite (algebraMap ℂ C(K, ℂ) a) := by
  rw [isLeftFinite_iff]
  have hle : leftTranslates (algebraMap ℂ C(K, ℂ) a) ≤
      Submodule.span ℂ {algebraMap ℂ C(K, ℂ) a} := by
    rw [leftTranslates, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    refine Submodule.subset_span ?_
    ext k
    simp
  exact Submodule.finiteDimensional_of_le hle

theorem IsLeftFinite.star {c : C(K, ℂ)} (hc : IsLeftFinite c) :
    IsLeftFinite (Star.star c) := by
  rw [isLeftFinite_iff] at *
  have hle : leftTranslates (Star.star c) ≤
      (leftTranslates c).map (starLinearEquiv ℂ (A := C(K, ℂ))).toLinearMap := by
    rw [leftTranslates, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    refine ⟨c.comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩,
      Submodule.subset_span ⟨h, rfl⟩, ?_⟩
    ext k
    simp
  have hfg : ((leftTranslates c).map (starLinearEquiv ℂ (A := C(K, ℂ))).toLinearMap).FG :=
    Submodule.FG.map _ ((Submodule.fg_iff_finiteDimensional _).2 hc)
  have := (Submodule.fg_iff_finiteDimensional _).1 hfg
  exact Submodule.finiteDimensional_of_le hle

variable (K) in
/-- The star subalgebra of left-finite continuous functions on `K`. -/
def leftFiniteSubalgebra : StarSubalgebra ℂ C(K, ℂ) where
  carrier := {c | IsLeftFinite c}
  mul_mem' := IsLeftFinite.mul
  one_mem' := by
    show IsLeftFinite 1
    simpa only [map_one] using isLeftFinite_algebraMap (K := K) 1
  add_mem' := IsLeftFinite.add
  zero_mem' := by
    show IsLeftFinite 0
    simpa only [map_zero] using isLeftFinite_algebraMap (K := K) 0
  algebraMap_mem' a := isLeftFinite_algebraMap a
  star_mem' := IsLeftFinite.star

theorem mem_leftFiniteSubalgebra {c : C(K, ℂ)} : c ∈ leftFiniteSubalgebra K ↔ IsLeftFinite c :=
  Iff.rfl

/-- Stone–Weierstrass: if left-finite functions separate the points of `K`, they are dense. -/
theorem exists_isLeftFinite_dist_lt [CompactSpace K]
    (hsep : ∀ x y : K, x ≠ y → ∃ c : C(K, ℂ), IsLeftFinite c ∧ c x ≠ c y)
    (φ : C(K, ℂ)) {δ : ℝ} (hδ : 0 < δ) : ∃ c : C(K, ℂ), IsLeftFinite c ∧ dist c φ < δ := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (leftFiniteSubalgebra K) fun x y hxy => by
      obtain ⟨c, hc, hne⟩ := hsep x y hxy
      exact ⟨c, ⟨c, mem_leftFiniteSubalgebra.2 hc, rfl⟩, hne⟩
  have hφ : φ ∈ closure ((leftFiniteSubalgebra K : Set C(K, ℂ))) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨c, hc, hcφ⟩ := Metric.mem_closure_iff.1 hφ δ hδ
  exact ⟨c, mem_leftFiniteSubalgebra.1 hc, by rwa [dist_comm]⟩

end LeftFinite

section Constant

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- A constant function has itself as weak integral against a probability measure. -/
theorem hasWeakIntegral_const (v : V) : HasWeakIntegral μ (fun _ : K => v) v := by
  intro ℓ
  refine ⟨integrable_const _, ?_⟩
  simp

end Constant

section Average

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
  [T2Space V] [CompleteSpace V]
variable (σ : K →* (V →L[ℂ] V))

/-- The average `∫ c(k) σ(k) w dk` of the orbit of `w` against a continuous function `c`. -/
def compactAverage (c : C(K, ℂ)) (w : V) : V :=
  weakIntegral μ fun k => c k • σ k w

variable {μ σ}

theorem hasWeakIntegral_compactAverage (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (c : C(K, ℂ)) (w : V) :
    HasWeakIntegral μ (fun k => c k • σ k w) (compactAverage μ σ c w) :=
  hasWeakIntegral_weakIntegral_of_continuous_hasCompactSupport
    (c.continuous.smul (continuous_orbit hσ w))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))

theorem compactAverage_eq (hσ : Continuous fun p : K × V => σ p.1 p.2) {c : C(K, ℂ)} {w v : V}
    (h : HasWeakIntegral μ (fun k => c k • σ k w) v) : compactAverage μ σ c w = v :=
  (hasWeakIntegral_compactAverage hσ c w).unique h

theorem compactAverage_add (hσ : Continuous fun p : K × V => σ p.1 p.2) (c : C(K, ℂ))
    (w₁ w₂ : V) :
    compactAverage μ σ c (w₁ + w₂) = compactAverage μ σ c w₁ + compactAverage μ σ c w₂ :=
  compactAverage_eq hσ <| by
    simpa only [map_add, smul_add] using
      (hasWeakIntegral_compactAverage hσ c w₁).add (hasWeakIntegral_compactAverage hσ c w₂)

theorem compactAverage_smul (hσ : Continuous fun p : K × V => σ p.1 p.2) (c : C(K, ℂ))
    (a : ℂ) (w : V) :
    compactAverage μ σ c (a • w) = a • compactAverage μ σ c w :=
  compactAverage_eq hσ <| by
    simpa only [map_smul, smul_comm (c _) a] using
      (hasWeakIntegral_compactAverage hσ c w).const_smul a

theorem compactAverage_add_left (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (c₁ c₂ : C(K, ℂ)) (w : V) :
    compactAverage μ σ (c₁ + c₂) w = compactAverage μ σ c₁ w + compactAverage μ σ c₂ w :=
  compactAverage_eq hσ <| by
    simpa only [ContinuousMap.add_apply, add_smul] using
      (hasWeakIntegral_compactAverage hσ c₁ w).add (hasWeakIntegral_compactAverage hσ c₂ w)

theorem compactAverage_smul_left (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (a : ℂ) (c : C(K, ℂ)) (w : V) :
    compactAverage μ σ (a • c) w = a • compactAverage μ σ c w :=
  compactAverage_eq hσ <| by
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul] using
      (hasWeakIntegral_compactAverage hσ c w).const_smul a

/-- If `σ` acts jointly continuously, averages `compactAverage μ σ c w` of vectors `w` of a closed
`σ`-invariant subspace `W` lie in `W`. -/
theorem compactAverage_mem (hσ : Continuous fun p : K × V => σ p.1 p.2) (W : Submodule ℂ V)
    (hW : IsClosed (W : Set V)) (hWσ : ∀ k, ∀ w ∈ W, σ k w ∈ W) (c : C(K, ℂ)) {w : V}
    (hw : w ∈ W) : compactAverage μ σ c w ∈ W :=
  (hasWeakIntegral_compactAverage hσ c w).mem_of_ae_mem W hW
    (Eventually.of_forall fun k => W.smul_mem _ (hWσ k w hw))

variable (μ) in
/-- The average as a linear function of the weight, at a fixed vector. -/
def compactAverageWeight (hσ : Continuous fun p : K × V => σ p.1 p.2) (w : V) :
    C(K, ℂ) →ₗ[ℂ] V where
  toFun c := compactAverage μ σ c w
  map_add' c₁ c₂ := compactAverage_add_left hσ c₁ c₂ w
  map_smul' a c := compactAverage_smul_left hσ a c w

variable [IsTopologicalGroup K] [T2Space K]

variable (μ) in
/-- The average as a continuous linear operator. -/
def compactAverageCLM (hσ : Continuous fun p : K × V => σ p.1 p.2) (c : C(K, ℂ)) :
    V →L[ℂ] V where
  toFun := compactAverage μ σ c
  map_add' := compactAverage_add hσ c
  map_smul' := compactAverage_smul hσ c
  cont := by
    have := continuous_weakIntegral_of_continuous_uncurry (μ := μ) (C := univ)
      (F := fun (w : V) (k : K) => c k • σ k w) isCompact_univ (fun _ _ hk => absurd trivial hk)
      ((c.continuous.comp continuous_snd).smul (hσ.comp continuous_swap))
    exact this

omit [IsTopologicalGroup K] in
@[simp] theorem compactAverageCLM_apply (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (c : C(K, ℂ)) (w : V) : compactAverageCLM μ hσ c w = compactAverage μ σ c w :=
  rfl

omit [T2Space K] in
/-- For a left-invariant probability measure `μ` and a jointly continuous action `σ`, translating an
average by `σ h` translates the weight on the left: `σ h (∫ c(k) σ(k) w dk) = ∫ c(h⁻¹ k) σ(k) w dk`.
-/
theorem map_compactAverage [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2) (h : K)
    (c : C(K, ℂ)) (w : V) :
    σ h (compactAverage μ σ c w) =
      compactAverage μ σ (c.comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩) w := by
  symm
  apply compactAverage_eq hσ
  rw [← hasWeakIntegral_comp_mul_left_iff (μ := μ) h]
  have := (hasWeakIntegral_compactAverage (μ := μ) hσ c w).map (σ h)
  refine this.congr_ae (Eventually.of_forall fun k => ?_)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, inv_mul_cancel_left, map_smul,
    map_mul]
  rfl

omit [T2Space K] in
/-- For a left-invariant probability measure `μ` and a jointly continuous action `σ`, averages
against left-finite weights are orbit-finite. -/
theorem isOrbitFinite_compactAverage [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2)
    {c : C(K, ℂ)} (hc : IsLeftFinite c) (w : V) :
    IsOrbitFinite σ (compactAverage μ σ c w) := by
  unfold IsOrbitFinite
  have hle : Submodule.span ℂ (Set.range fun k : K => σ k (compactAverage μ σ c w)) ≤
      (Submodule.span ℂ (Set.range fun h : K =>
        c.comp ⟨fun k => h⁻¹ * k, continuous_const.mul continuous_id⟩)).map
          (compactAverageWeight μ hσ w) := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    show σ h (compactAverage μ σ c w) ∈ _
    rw [map_compactAverage hσ]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨h, rfl⟩)
  have : FiniteDimensional ℂ _ := hc
  exact Submodule.finiteDimensional_of_le hle

variable (μ) in
/-- The intertwiner `y ↦ ∫ (τ k⁻¹ *ᵥ y)ᵢ σ(k) w dk` from a continuous matrix representation `τ`
into `σ`. -/
def averageIntertwiner [μ.IsMulLeftInvariant] (hσ : Continuous fun p : K × V => σ p.1 p.2)
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) (i : Fin d) (w : V) :
    intertwinersOf σ d τ :=
  ⟨(compactAverageWeight μ hσ w).comp (matrixCoeffWeight τ hτ i), by
    intro h y
    show compactAverage μ σ _ w = σ h (compactAverage μ σ _ w)
    rw [map_compactAverage hσ]
    congr 1
    ext k
    simp only [matrixCoeffWeight_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Matrix.mulVec_mulVec, _root_.mul_inv_rev, inv_inv, map_mul]⟩

omit [T2Space K] in
theorem averageIntertwiner_apply [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2)
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) (i : Fin d) (w : V)
    (y : Fin d → ℂ) :
    (averageIntertwiner μ hσ τ hτ i w : (Fin d → ℂ) →ₗ[ℂ] V) y =
      compactAverage μ σ (matrixCoeffWeight τ hτ i y) w :=
  rfl


omit [T2Space K] in
/-- Let `μ` be a left-invariant probability measure, `σ` a jointly continuous action, and suppose
`σ` is admissible: the intertwiners from every continuous matrix representation into `σ` form a
finite-dimensional space. Then an orbit-finite vector `v` is a finite sum of averages `∫ cᵢ(k) σ(k)
bᵢ dk` of vectors `bᵢ` of the span of its orbit, where each operator `w ↦ ∫ cᵢ(k) σ(k) w dk` has
range in a finite-dimensional subspace `Mᵢ`. -/
theorem exists_sum_compactAverage_of_isOrbitFinite [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (hadm : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (intertwinersOf σ d τ))
    {v : V} (hv : IsOrbitFinite σ v) :
    ∃ (d : ℕ) (b : Fin d → V) (c : Fin d → C(K, ℂ)) (M : Fin d → Submodule ℂ V),
      (∀ i, b i ∈ Submodule.span ℂ (Set.range fun k : K => σ k v)) ∧
      (∀ i, FiniteDimensional ℂ (M i)) ∧ (∀ i w, compactAverage μ σ (c i) w ∈ M i) ∧
      v = ∑ i, compactAverage μ σ (c i) (b i) := by
  classical
  set F := Submodule.span ℂ (Set.range fun k : K => σ k v) with hF
  have : FiniteDimensional ℂ F := hv
  have hFσ : ∀ k, ∀ x ∈ F, σ k x ∈ F := by
    intro k x hx
    have hle : F.map (σ k : V →ₗ[ℂ] V) ≤ F := by
      rw [hF, Submodule.map_span_le]
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨k * h, by simp [map_mul]⟩
    exact hle (Submodule.mem_map_of_mem hx)
  have hv0 : v ∈ F := Submodule.subset_span ⟨1, by simp⟩
  let ρ : K →* (F →ₗ[ℂ] F) :=
    { toFun := fun k => (σ k : V →ₗ[ℂ] V).restrict (hFσ k)
      map_one' := by
        ext x
        simp
      map_mul' := fun k h => by
        ext x
        simp [map_mul] }
  let b := Module.finBasis ℂ F
  let d := Module.finrank ℂ F
  let τ : K →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun k => LinearMap.toMatrix b b (ρ k)
      map_one' := by
        rw [map_one]
        exact LinearMap.toMatrix_one b
      map_mul' := fun k h => by
        rw [map_mul]
        exact LinearMap.toMatrix_mul b _ _ }
  have hτ : Continuous τ := by
    refine continuous_matrix fun i j => ?_
    show Continuous fun k => LinearMap.toMatrix b b (ρ k) i j
    simp only [LinearMap.toMatrix_apply]
    have h1 : Continuous fun k : K => (⟨σ k (b j : V), hFσ k _ (b j).2⟩ : F) :=
      (continuous_orbit hσ _).subtype_mk _
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp h1
  let a : Fin d → ℂ := b.repr ⟨v, hv0⟩
  have key : ∀ k, ∑ i, (τ k⁻¹ *ᵥ a) i • σ k (b i : V) = v := by
    intro k
    have h1 : τ k⁻¹ *ᵥ a = b.repr (ρ k⁻¹ ⟨v, hv0⟩) :=
      LinearMap.toMatrix_mulVec_repr b b _ _
    have h2 : ((ρ k⁻¹ ⟨v, hv0⟩ : F) : V) = σ k⁻¹ v := rfl
    rw [h1]
    calc ∑ i, (b.repr (ρ k⁻¹ ⟨v, hv0⟩)) i • σ k (b i : V)
        = σ k (Subtype.val (∑ i, (b.repr (ρ k⁻¹ ⟨v, hv0⟩)) i • b i)) := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      _ = v := by
          have h3 : σ k (σ k⁻¹ v) = σ (k * k⁻¹) v := by
            rw [map_mul]
            rfl
          rw [b.sum_repr, h2, h3, mul_inv_cancel, map_one]
          rfl
  refine ⟨d, fun i => (b i : V), fun i => matrixCoeffWeight τ hτ i a,
    fun i => (intertwinersOf σ d τ).map (LinearMap.applyₗ a), fun i => (b i).2, fun i => ?_,
    fun i w => ?_, ?_⟩
  · have := hadm d τ hτ
    infer_instance
  · exact Submodule.mem_map.2 ⟨_, (averageIntertwiner μ hσ τ hτ i w).2, rfl⟩
  · have hsum := HasWeakIntegral.finset_sum (μ := μ) Finset.univ fun i _ =>
      hasWeakIntegral_compactAverage hσ (matrixCoeffWeight τ hτ i a) (b i : V)
    refine (hasWeakIntegral_const (μ := μ) v).unique (hsum.congr_ae ?_)
    exact Eventually.of_forall fun k => by simpa using key k

/-- Let `μ` be a left-invariant probability measure and `σ` a jointly continuous admissible action
(finite-dimensional intertwiner spaces from continuous matrix representations). If an orbit-finite
vector `x` lies in the closure of a subspace `S` whose closure is `σ`-invariant, and all averages of
vectors of `S` lie in a subspace `P`, then `x ∈ P`. -/
theorem mem_of_isOrbitFinite_of_mem_closure [μ.IsMulLeftInvariant]
    (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (hadm : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (intertwinersOf σ d τ))
    {x : V} (hx : IsOrbitFinite σ x) (S P : Submodule ℂ V)
    (hSσ : ∀ k, ∀ y ∈ S.topologicalClosure, σ k y ∈ S.topologicalClosure)
    (hxS : x ∈ S.topologicalClosure) (hSP : ∀ c : C(K, ℂ), ∀ y ∈ S, compactAverage μ σ c y ∈ P) :
    x ∈ P := by
  obtain ⟨d, b, c, M, hb, hM, hcM, hsum⟩ :=
    exists_sum_compactAverage_of_isOrbitFinite (μ := μ) hσ hadm hx
  have hspan : Submodule.span ℂ (Set.range fun k : K => σ k x) ≤ S.topologicalClosure := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hSσ k x hxS
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := hM i
  have hclosed : IsClosed ((P ⊓ M i : Submodule ℂ V) : Set V) :=
    Submodule.closed_of_finiteDimensional _
  have hmaps : MapsTo (compactAverageCLM μ hσ (c i)) (S : Set V) ((P ⊓ M i : Submodule ℂ V) :
      Set V) := fun y hy => ⟨hSP (c i) y hy, hcM i y⟩
  have hbi : (b i) ∈ closure (S : Set V) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hspan (hb i)
  have := map_mem_closure (compactAverageCLM μ hσ (c i)).continuous hbi hmaps
  rw [hclosed.closure_eq] at this
  exact this.1

omit [Group K] [T2Space V] [CompleteSpace V] [IsTopologicalGroup K] [T2Space K] in
/-- If `p` is a continuous real seminorm, `F` is continuous and `v` is a weak integral of `k ↦ c(k)
F(k)`, then `p v ≤ ∫ |c(k)| (p (F k) + p (i F k)) dk`. -/
theorem seminorm_le_integral_of_hasWeakIntegral (p : Seminorm ℝ V) (hp : Continuous p)
    {F : K → V} (hF : Continuous F) (c : C(K, ℂ)) {v : V}
    (h : HasWeakIntegral μ (fun k => c k • F k) v) :
    p v ≤ ∫ k, ‖c k‖ * (p (F k) + p (Complex.I • F k)) ∂μ := by
  have hint : ∀ g : K → ℝ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  refine (h.seminorm_le p hp (hint _ (hp.comp (c.continuous.smul hF)))).trans ?_
  refine integral_mono (hint _ (hp.comp (c.continuous.smul hF)))
    (hint _ (c.continuous.norm.mul ((continuous_seminorm_add_I p hp).comp hF))) fun k => ?_
  exact seminorm_complex_smul_le p (c k) (F k)

omit [IsTopologicalGroup K] in
/-- An approximate identity: if `μ` is a probability measure that is positive on nonempty open sets,
`σ` acts jointly continuously and `p` is a continuous real seminorm, then for every `ε > 0` there is
a weight `φ` with `p (∫ φ(k) σ(k) w dk - w) < ε`. -/
theorem exists_seminorm_compactAverage_sub_lt [μ.IsOpenPosMeasure]
    (hσ : Continuous fun p : K × V => σ p.1 p.2) (p : Seminorm ℝ V) (hp : Continuous p)
    (w : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C(K, ℂ), p (compactAverage μ σ φ w - w) < ε := by
  set q : V → ℝ := fun y => p y + p (Complex.I • y) with hq
  have hqc : Continuous q := continuous_seminorm_add_I p hp
  set U : Set K := {k | q (σ k w - w) < ε / 2} with hU
  have hUo : IsOpen U :=
    isOpen_lt (hqc.comp ((continuous_orbit hσ w).sub continuous_const)) continuous_const
  have h1U : (1 : K) ∈ U := by
    show q (σ 1 w - w) < ε / 2
    simpa [hq] using half_pos hε
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl
    isClosed_singleton (disjoint_singleton_right.2 fun h => h h1U)
  have hfnn : ∀ k, 0 ≤ f k := fun k => (hf01 k).1
  have hI : 0 < ∫ k, f k ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hfnn (x := 1) (by rw [hf1 rfl]; norm_num)
  set I := ∫ k, f k ∂μ with hIdef
  let φ : C(K, ℂ) := ⟨fun k => ((f k / I : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (f.continuous.div_const I)⟩
  have hφ : ∀ k, φ k = ((f k / I : ℝ) : ℂ) := fun k => rfl
  have hφn : ∀ k, ‖φ k‖ = f k / I := fun k => by
    rw [hφ, Complex.norm_of_nonneg (div_nonneg (hfnn k) hI.le)]
  have hφint : Integrable (fun k => φ k) μ :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ1 : ∫ k, φ k ∂μ = 1 := by
    simp only [hφ, integral_complex_ofReal, integral_div, ← hIdef, div_self hI.ne',
      Complex.ofReal_one]
  have hwi : HasWeakIntegral μ (fun k => φ k • (σ k w - w)) (compactAverage μ σ φ w - w) := by
    have := (hasWeakIntegral_compactAverage hσ φ w).sub (hasWeakIntegral_smul_const hφint w)
    rw [hφ1, one_smul] at this
    simpa only [smul_sub] using this
  refine ⟨φ, (seminorm_le_integral_of_hasWeakIntegral p hp
    ((continuous_orbit hσ w).sub continuous_const) φ hwi).trans_lt ?_⟩
  have hbound : ∀ k, ‖φ k‖ * (p (σ k w - w) + p (Complex.I • (σ k w - w))) ≤
      f k / I * (ε / 2) := by
    intro k
    rw [hφn]
    by_cases hk : k ∈ U
    · exact mul_le_mul_of_nonneg_left (le_of_lt hk) (div_nonneg (hfnn k) hI.le)
    · rw [hf0 hk]
      simp
  have hint : ∀ g : K → ℝ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  refine (integral_mono (hint _ (φ.continuous.norm.mul
    (hqc.comp ((continuous_orbit hσ w).sub continuous_const))))
    (hint _ ((f.continuous.div_const I).mul continuous_const)) hbound).trans_lt ?_
  show ∫ k, f k / I * (ε / 2) ∂μ < ε
  rw [integral_mul_const, integral_div, ← hIdef, div_self hI.ne', one_mul]
  linarith

variable (μ) in
/-- Let `μ` be a left-invariant probability measure that is positive on nonempty open sets, let `σ`
act jointly continuously, and suppose left-finite functions separate the points of `K`. Then the
orbit-finite vectors of a closed `σ`-invariant subspace `W` are dense in `W`. -/
theorem mem_closure_isOrbitFinite [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hσ : Continuous fun p : K × V => σ p.1 p.2)
    (hsep : ∀ x y : K, x ≠ y → ∃ c : C(K, ℂ), IsLeftFinite c ∧ c x ≠ c y)
    (W : Submodule ℂ V) (hW : IsClosed (W : Set V)) (hWσ : ∀ k, ∀ w ∈ W, σ k w ∈ W)
    {w : V} (hw : w ∈ W) : w ∈ closure {x | IsOrbitFinite σ x ∧ x ∈ W} := by
  rw [mem_closure_iff_nhds]
  intro t ht
  have h0 : {y : V | w + y ∈ t} ∈ 𝓝 (0 : V) :=
    (continuous_const_add w).continuousAt.preimage_mem_nhds (by simpa using ht)
  obtain ⟨p, hp, hpt⟩ := exists_continuous_seminorm_ball_subset h0
  obtain ⟨φ, hφ⟩ := exists_seminorm_compactAverage_sub_lt (μ := μ) hσ p hp w
    (by norm_num : (0 : ℝ) < 1 / 2)
  set q : V → ℝ := fun y => p y + p (Complex.I • y) with hq
  have hqc : Continuous q := continuous_seminorm_add_I p hp
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_bound_of_continuousOn
    (hqc.comp (continuous_orbit hσ w)).continuousOn
  have hM' : ∀ k, q (σ k w) ≤ M := fun k =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM k (mem_univ k)))
  have hM0 : 0 ≤ M := by
    have := hM 1 (mem_univ 1)
    exact (norm_nonneg _).trans this
  set δ := 1 / (2 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨c, hc, hcφ⟩ := exists_isLeftFinite_dist_lt hsep φ hδ0
  refine ⟨compactAverage μ σ c w, ?_, isOrbitFinite_compactAverage hσ hc w,
    compactAverage_mem hσ W hW hWσ c hw⟩
  have hsplit : compactAverage μ σ c w - w =
      compactAverage μ σ (c - φ) w + (compactAverage μ σ φ w - w) := by
    rw [sub_eq_add_neg c φ, compactAverage_add_left hσ, ← neg_one_smul ℂ φ,
      compactAverage_smul_left hσ]
    simp only [neg_one_smul]
    abel
  have hdiff : p (compactAverage μ σ (c - φ) w) ≤ δ * M := by
    refine (seminorm_le_integral_of_hasWeakIntegral p hp (continuous_orbit hσ w) (c - φ)
      (hasWeakIntegral_compactAverage hσ (c - φ) w)).trans ?_
    have hint : ∀ g : K → ℝ, Continuous g → Integrable g μ := fun g hg =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    refine (integral_mono (hint _ ((c - φ).continuous.norm.mul (hqc.comp (continuous_orbit hσ w))))
      (hint (fun _ => δ * M) continuous_const) fun k => ?_).trans_eq ?_
    · show ‖(c - φ) k‖ * q (σ k w) ≤ δ * M
      refine mul_le_mul ?_ (hM' k) (by positivity) hδ0.le
      exact ((c - φ).norm_coe_le_norm k).trans (by rw [← dist_eq_norm]; exact hcφ.le)
    · simp
  have hδM : δ * M < 1 / 2 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlt : p (compactAverage μ σ c w - w) < 1 := calc
    p (compactAverage μ σ c w - w)
      ≤ p (compactAverage μ σ (c - φ) w) + p (compactAverage μ σ φ w - w) := by
        rw [hsplit]
        exact map_add_le_add p _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt (hdiff.trans hδM.le) hφ
    _ = 1 := by norm_num
  simpa using hpt _ hlt

end Average

end Langlands.Analysis
