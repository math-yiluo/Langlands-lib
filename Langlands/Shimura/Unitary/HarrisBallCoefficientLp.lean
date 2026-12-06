import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Shimura.Unitary.HarrisBallPolarIntegral

/-! # Polar integrability of compact-finite matrix coefficients -/

noncomputable section

open Filter MeasureTheory Langlands.FiniteVectors Langlands.Archimedean
open scoped BigOperators ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

section FiniteSubspaces

variable {G E : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X Y : Submodule ℂ E} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (π : G →* (E →L[ℂ] E))
  (b : OrthonormalBasis ι ℂ X) (c : OrthonormalBasis κ ℂ Y)

local notation "coeff" => fun x y g => inner ℂ x (π g y)

/-- The Hilbert–Schmidt norm of the matrix between two orthonormal bases of subspaces. -/
def compactCoefficientNorm (g : G) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖coeff (b i : E) (c j : E) g‖ ^ 2)

private theorem action_mul_apply (g h : G) (x : E) :
    π (g * h) x = π g (π h x) := by
  rw [map_mul]
  rfl

private theorem inner_action_inv (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (g : G) (x y : E) : inner ℂ x (π g y) = inner ℂ (π g⁻¹ x) y := by
  have hx : π g (π g⁻¹ x) = x := by
    rw [← action_mul_apply, mul_inv_cancel, map_one]
    rfl
  simpa only [hx] using hunit g (π g⁻¹ x) y

private def compactSubspaceIsometry {K : Subgroup G} {X : Submodule ℂ E}
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hX : ∀ (k : K) (x : X), π k.val x.val ∈ X) (k : K) : X ≃ₗᵢ[ℂ] X where
  toFun x := ⟨π k.val x.val, hX k x⟩
  invFun x := ⟨π k⁻¹.val x.val, hX k⁻¹ x⟩
  left_inv x := Subtype.ext (by
    change π (k⁻¹ : K).val (π k.val x.val) = x.val
    rw [← action_mul_apply, Subgroup.coe_inv, inv_mul_cancel, map_one]
    rfl)
  right_inv x := Subtype.ext (by
    change π k.val (π (k⁻¹ : K).val x.val) = x.val
    rw [← action_mul_apply, Subgroup.coe_inv, mul_inv_cancel, map_one]
    rfl)
  map_add' x y := Subtype.ext ((π k.val).map_add x.val y.val)
  map_smul' z x := Subtype.ext ((π k.val).map_smul z x.val)
  norm_map' x := by
    change ‖π k.val x.val‖ = ‖x.val‖
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hunit]

private theorem sum_sq_norm_inner_subspace {X : Submodule ℂ E}
    [X.HasOrthogonalProjection] (b : OrthonormalBasis ι ℂ X) (x : E) :
    ∑ i, ‖inner ℂ (b i : E) x‖ ^ 2 = ‖X.orthogonalProjectionOnto x‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right (X.orthogonalProjectionOnto x)]
  simp_rw [X.inner_orthogonalProjectionOnto_eq_of_mem_left]

private theorem compactCoefficientNorm_eq_basis [X.HasOrthogonalProjection]
    [Y.HasOrthogonalProjection] (b' : OrthonormalBasis ι ℂ X)
    (c' : OrthonormalBasis κ ℂ Y)
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) (g : G) :
    compactCoefficientNorm π b c g = compactCoefficientNorm π b' c' g := by
  have hleft : compactCoefficientNorm π b c g = compactCoefficientNorm π b' c g := by
    have hs (v : OrthonormalBasis ι ℂ X) :
        ∑ i, ∑ j, ‖coeff (v i : E) (c j : E) g‖ ^ 2 =
          ∑ j, ‖X.orthogonalProjectionOnto (π g (c j : E))‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => sum_sq_norm_inner_subspace v _
    unfold compactCoefficientNorm
    rw [hs b, hs b']
  rw [hleft]
  unfold compactCoefficientNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs (v : OrthonormalBasis κ ℂ Y) :
      ∑ j, ‖coeff (b' i : E) (v j : E) g‖ ^ 2 =
        ‖Y.orthogonalProjectionOnto (π g⁻¹ (b' i : E))‖ ^ 2 := by
    calc
      _ = ∑ j, ‖inner ℂ (v j : E) (π g⁻¹ (b' i : E))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change ‖inner ℂ (b' i : E) (π g (v j : E))‖ ^ 2 = _
        rw [inner_action_inv π hunit g, norm_inner_symm]
      _ = _ := sum_sq_norm_inner_subspace v _
  exact (hs c).trans (hs c').symm

private theorem compactCoefficientNorm_biinvariant {K : Subgroup G}
    [X.HasOrthogonalProjection] [Y.HasOrthogonalProjection]
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hX : ∀ (k : K) (x : X), π k.val x.val ∈ X)
    (hY : ∀ (k : K) (y : Y), π k.val y.val ∈ Y)
    (k₁ k₂ : K) (g : G) :
    compactCoefficientNorm π b c (k₁.val * g * k₂.val) = compactCoefficientNorm π b c g := by
  let e₁ := compactSubspaceIsometry π hunit hX k₁⁻¹
  let e₂ := compactSubspaceIsometry π hunit hY k₂
  calc
    _ = compactCoefficientNorm π (b.map e₁) (c.map e₂) g := by
      unfold compactCoefficientNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖inner ℂ (b i : E) (π (k₁.val * g * k₂.val) (c j : E))‖ ^ 2 = _
      rw [action_mul_apply, action_mul_apply, inner_action_inv π hunit k₁.val]
      rfl
    _ = _ := compactCoefficientNorm_eq_basis π _ _ b c hunit g

private theorem norm_coefficient_le (g : G) (i : ι) (j : κ) :
    ‖coeff (b i : E) (c j : E) g‖ ≤ compactCoefficientNorm π b c g := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ∑ j', ‖coeff (b i : E) (c j' : E) g‖ ^ 2 :=
      Finset.single_le_sum (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', ‖coeff (b i' : E) (c j' : E) g‖ ^ 2)
      (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i)

private theorem compactCoefficientNorm_le_sum (g : G) :
    compactCoefficientNorm π b c g ≤ ∑ i, ∑ j, ‖coeff (b i : E) (c j : E) g‖ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ i, (∑ j, ‖coeff (b i : E) (c j : E) g‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

variable [TopologicalSpace G]

private theorem continuous_coefficient (hπ : IsContinuousRepresentation π) (x y : E) :
    Continuous (coeff x y) :=
  continuous_const.inner (hπ.comp (continuous_id.prodMk continuous_const))

private theorem continuous_compactCoefficientNorm (hπ : IsContinuousRepresentation π) :
    Continuous (compactCoefficientNorm π b c) := by
  unfold compactCoefficientNorm
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ((continuous_coefficient π hπ (b i) (c j)).norm).pow 2)

private theorem memLp_compactCoefficientNorm_iff {Z : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (hπ : IsContinuousRepresentation π) {s : Z → G} (hs : Continuous s)
    (p : ℝ≥0∞) (μ : Measure Z) :
    MemLp (fun z => compactCoefficientNorm π b c (s z)) p μ ↔
      ∀ (x : X) (y : Y), MemLp (fun z => coeff (x : E) (y : E) (s z)) p μ := by
  constructor
  · intro h x y
    have hb (i : ι) (j : κ) :
        MemLp (fun z => coeff (b i : E) (c j : E) (s z)) p μ :=
      h.mono' ((continuous_coefficient π hπ (b i) (c j)).comp hs).aestronglyMeasurable
        (Eventually.of_forall fun z => norm_coefficient_le π b c (s z) i j)
    have hexpand (z : Z) : coeff (x : E) (y : E) (s z) =
        ∑ i, ∑ j, (star ⟪b i, x⟫_ℂ * ⟪c j, y⟫_ℂ) * coeff (b i : E) (c j : E) (s z) := by
      calc
        _ = coeff ((∑ i, ⟪b i, x⟫_ℂ • b i : X) : E) ((∑ j, ⟪c j, y⟫_ℂ • c j : Y) : E)
            (s z) := by rw [b.sum_repr', c.sum_repr']
        _ = _ := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, sum_inner,
            inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ac_rfl
    simp_rw [hexpand]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hb i j).const_mul _
  · intro h
    have hsum : MemLp (fun z => ∑ i, ∑ j, ‖coeff (b i : E) (c j : E) (s z)‖) p μ :=
      memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (h (b i) (c j)).norm
    exact hsum.mono' ((continuous_compactCoefficientNorm π b c hπ).comp hs).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        have hnonneg : 0 ≤ compactCoefficientNorm π b c (s z) := Real.sqrt_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact compactCoefficientNorm_le_sum π b c (s z))

end FiniteSubspaces

section Harris

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "a" => harrisBallBoost I d r
local notation "ν" => harrisBallRadialMeasure (r + 1)

variable [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]

private theorem memLp_biinvariant_iff (μ : Measure G) [μ.IsHaarMeasure] {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hptop : p ≠ ⊤) {F : G → ℝ} (hF : Continuous F)
    (hbi : ∀ (k₁ k₂ : K) (g : G), F (k₁.val * g * k₂.val) = F g) :
    MemLp F p μ ↔ MemLp (fun t => F (a t)) p ν := by
  have hFa : Continuous (fun t => F (a t)) := hF.comp continuous_harrisBallBoost
  have hG := hF.aestronglyMeasurable (μ := μ)
  have hν := hFa.aestronglyMeasurable (μ := ν)
  obtain ⟨c, hc, hctop, h⟩ := exists_harrisBallBoost_lintegral_radialMeasure μ
  have hpow : Measurable (fun g => ‖F g‖ₑ ^ p.toReal) :=
    (ENNReal.continuous_rpow_const.comp (continuous_enorm.comp hF)).measurable
  have heq := h _ hpow (fun k₁ k₂ g => by rw [hbi k₁ k₂ g])
  simp only [MemLp,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hptop hG,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hptop hν]
  rw [heq]
  exact ⟨fun hl => ENNReal.lt_top_of_mul_ne_top_right hl.ne (ne_of_gt hc),
    ENNReal.mul_lt_top hctop⟩

/-- The Haar and radial `L^p` tests agree for the coefficients between two
finite-dimensional compact subrepresentations. -/
theorem memLp_compactSubrepresentationCoefficients_iff_harrisBallBoost
    (μ : Measure G) [μ.IsHaarMeasure] (π : G →* (E →L[ℂ] E))
    (hπ : IsContinuousRepresentation π)
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hptop : p ≠ ⊤)
    (X Y : Subrepresentation (normCompactRepresentation K π))
    [FiniteDimensional ℂ X.toSubmodule] [FiniteDimensional ℂ Y.toSubmodule] :
    (∀ (x : X.toSubmodule) (y : Y.toSubmodule),
      MemLp (fun g => inner ℂ x.val (π g y.val)) p μ) ↔
    (∀ (x : X.toSubmodule) (y : Y.toSubmodule),
      MemLp (fun t => inner ℂ x.val (π (a t) y.val)) p ν) := by
  have hstable (S : Subrepresentation (normCompactRepresentation K π)) (k : K)
      (x : S.toSubmodule) : π k.val x.val ∈ S.toSubmodule :=
    S.apply_mem_toSubmodule k x.property
  let b := stdOrthonormalBasis ℂ X.toSubmodule
  let c := stdOrthonormalBasis ℂ Y.toSubmodule
  exact ((memLp_compactCoefficientNorm_iff π b c hπ continuous_id p μ).symm.trans
    (memLp_biinvariant_iff μ hp₀ hptop (continuous_compactCoefficientNorm π b c hπ)
      (compactCoefficientNorm_biinvariant π b c hunit (hstable X) (hstable Y)))).trans
    (memLp_compactCoefficientNorm_iff π b c hπ continuous_harrisBallBoost p ν)

/-- Haar \(L^p\) integrability of all compact-finite coefficients is equivalent
to the weighted radial \(L^p\) test for the same coefficients. -/
theorem memLp_compactFiniteCoefficients_iff_harrisBallBoost (μ : Measure G) [μ.IsHaarMeasure]
    (π : G →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)
    (hunit : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hptop : p ≠ ⊤) :
    (∀ x y : E, IsFiniteVector (normCompactRepresentation K π) x →
      IsFiniteVector (normCompactRepresentation K π) y →
      MemLp (fun g => inner ℂ x (π g y)) p μ) ↔
    (∀ x y : E, IsFiniteVector (normCompactRepresentation K π) x →
      IsFiniteVector (normCompactRepresentation K π) y →
      MemLp (fun t => inner ℂ x (π (a t) y)) p ν) := by
  let ρ := normCompactRepresentation K π
  constructor
  · intro h x y hx hy
    obtain ⟨X, hX, hxX⟩ := (isFiniteVector_iff ρ x).mp hx
    obtain ⟨Y, hY, hyY⟩ := (isFiniteVector_iff ρ y).mp hy
    exact (memLp_compactSubrepresentationCoefficients_iff_harrisBallBoost μ π hπ hunit
      hp₀ hptop X Y).mp (fun x' y' => h x'.val y'.val
        (isFiniteVector_of_mem ρ X x'.property) (isFiniteVector_of_mem ρ Y y'.property))
      ⟨x, hxX⟩ ⟨y, hyY⟩
  · intro h x y hx hy
    obtain ⟨X, hX, hxX⟩ := (isFiniteVector_iff ρ x).mp hx
    obtain ⟨Y, hY, hyY⟩ := (isFiniteVector_iff ρ y).mp hy
    exact (memLp_compactSubrepresentationCoefficients_iff_harrisBallBoost μ π hπ hunit
      hp₀ hptop X Y).mpr (fun x' y' => h x'.val y'.val
        (isFiniteVector_of_mem ρ X x'.property) (isFiniteVector_of_mem ρ Y y'.property))
      ⟨x, hxX⟩ ⟨y, hyY⟩

end Harris

end Langlands.Shimura
