import Langlands.Representation.RealReductive.CartanSliceTraceExpansion
import Langlands.Representation.RealReductive.RegularCartanRadialExpansion

/-! # Local numerators on a translated regular Cartan slice -/

noncomputable section

open Filter Set Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators Classical ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀) {J : Type i} [Fintype J]

/-- The normalized character is a finite sum of exponentials near the
base point. Repeated exponents and zero coefficients are allowed. -/
def HasCartanSliceNumerator (ρ : H →ₗ[ℂ] ℂ) (g : G) (θ : G → ℂ)
    (Λ : J → H →ₗ[ℂ] ℂ) (κ : J → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : 𝔱),
    Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x) *
      (∏ i : B.NegativeLetterIndex,
        (1 - R.cartanSliceAdjointEigenvalue B (g * R.cartanSlice 𝔱 x) i)) *
      θ (g * R.cartanSlice 𝔱 x) =
      ∑ j, κ j * Complex.exp (R.cartanSliceRestrictForm 𝔱 (Λ j) x)

theorem adjoint_mul_cartanSlice_fixes (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (x : 𝔱) :
    ∀ Y ∈ 𝔱, R.adjoint (g * R.cartanSlice 𝔱 x) Y = Y := by
  intro Y hY
  rw [map_mul, LinearEquiv.mul_apply,
    (R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱 x).2 Y hY, hfix Y hY]

set_option maxHeartbeats 600000 in
theorem cartanSliceAdjointEigenvalue_mul_cartanSlice (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (x : 𝔱) (i : Fin B.n) :
    R.cartanSliceAdjointEigenvalue B (g * R.cartanSlice 𝔱 x) i =
      cartanSliceTwist B e (R.cartanSliceAdjointEigenvalue B g) x i := by
  obtain ⟨a, ha, -, -, ht⟩ := R.exists_cartanSliceTwist_of_regular 𝔱 B h𝔱 g
    (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix)
    (V := ∅) (fun _ hx => False.elim hx)
  have he : a = R.cartanSliceAdjointEigenvalue B g := by
    funext j
    apply smul_left_injective ℂ (B.b.ne_zero j)
    exact (ha j).symm.trans
      (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix B j)
  rw [← he]
  apply smul_left_injective ℂ (B.b.ne_zero i)
  exact (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱
    (R.adjoint_mul_cartanSlice_fixes h𝔱 hfix x) B i).symm.trans (ht x i)

set_option maxHeartbeats 600000 in
theorem exists_cartanSliceNumerator_of_expansion (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) {ρ ν : H →ₗ[ℂ] ℂ} {V : Set 𝔱}
    (hV : V ∈ 𝓝 (0 : 𝔱)) {θ : G → ℂ}
    (hexp : R.HasCartanSliceExpansion 𝔱 B ρ ν g V θ) [Fintype (rootReflectionGroup H)] :
    ∃ κ, R.HasCartanSliceNumerator B ρ g θ
      (fun w : rootReflectionGroup H => w.val.symm ν) κ := by
  obtain ⟨a, κ, ha, he⟩ := hexp
  have heq : a = R.cartanSliceAdjointEigenvalue B g := by
    funext i
    apply smul_left_injective ℂ (B.b.ne_zero i)
    exact (ha i).symm.trans
      (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix B i)
  subst a
  refine ⟨κ, ?_⟩
  filter_upwards [hV] with x hx
  have h := he hx
  simp only [finsum_eq_sum_of_fintype] at h
  simp only [R.cartanSliceAdjointEigenvalue_mul_cartanSlice B h𝔱 hfix]
  exact h

set_option maxHeartbeats 600000 in
/-- Moving the base point along the Cartan changes only the coefficients. -/
theorem eventually_cartanSliceNumerator_mul_cartanSlice
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G} {ρ : H →ₗ[ℂ] ℂ}
    {θ : G → ℂ} {Λ : J → H →ₗ[ℂ] ℂ} {κ : J → ℂ}
    (h : R.HasCartanSliceNumerator B ρ g θ Λ κ) :
    ∀ᶠ x in 𝓝 (0 : 𝔱), R.HasCartanSliceNumerator B ρ (g * R.cartanSlice 𝔱 x) θ Λ
      (fun j => κ j * Complex.exp (R.cartanSliceRestrictForm 𝔱 (Λ j) x) /
        Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x)) := by
  unfold HasCartanSliceNumerator at h
  filter_upwards [eventually_eventually_nhds.2 h] with x hx
  have ht : Tendsto (fun y : 𝔱 => x + y) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun y : 𝔱 => x + y) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  filter_upwards [ht.eventually hx] with y hy
  simp only [map_add, Complex.exp_add, R.cartanSlice_add 𝔱 h𝔱, ← mul_assoc] at hy
  apply mul_left_cancel₀ (Complex.exp_ne_zero (R.cartanSliceRestrictForm 𝔱 ρ x))
  simp only [← mul_assoc]
  rw [hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

theorem eventually_isRegular_mul_cartanSlice (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    {g : G} (hg : R.IsRegular g) : ∀ᶠ x in 𝓝 (0 : 𝔱), R.IsRegular (g * R.cartanSlice 𝔱 x) := by
  have hc : Continuous (fun x : 𝔱 => g * R.cartanSlice 𝔱 x) :=
    continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
  have ht : Tendsto (fun x : 𝔱 => g * R.cartanSlice 𝔱 x) (𝓝 0) (𝓝 g) := by
    simpa only [R.cartanSlice_zero, mul_one] using hc.tendsto 0
  exact ht.eventually (R.isOpen_regularSet.mem_nhds hg)

set_option maxHeartbeats 900000 in
/-- At a regular point the denominator is invertible locally. Dividing the
numerator gives the expansion in the form used for central differentiation. -/
theorem geometricExpansion_of_cartanSliceNumerator
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G} (hg : R.IsRegular g)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) {ρ : H →ₗ[ℂ] ℂ}
    {θ : G → ℂ} {Λ : J → H →ₗ[ℂ] ℂ} {κ : J → ℂ}
    (h : R.HasCartanSliceNumerator B ρ g θ Λ κ) :
    ∀ᶠ y in 𝓝 (0 : 𝔱), θ (g * R.cartanSlice 𝔱 y) =
      ∑ j, geometricExponential ((Λ j - ρ).comp (e).toLinearMap)
        (cartanSliceRootForm B e) (fun i => R.cartanSliceAdjointEigenvalue B g i) (κ j) y := by
  filter_upwards [h, R.eventually_isRegular_mul_cartanSlice 𝔱 hg] with y hy hreg
  let Q := ∏ i : B.NegativeLetterIndex,
    (1 - R.cartanSliceAdjointEigenvalue B (g * R.cartanSlice 𝔱 y) i)
  have ha := R.realWeight_zero_of_cartanSliceAdjointEigenvalue_eq_one h𝔱 hreg
    (R.adjoint_mul_cartanSlice_fixes h𝔱 hfix y) B
  have hQ : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi => (ne_of_lt i.2) (ha i hi.symm)
  let r := R.cartanSliceRestrictForm 𝔱 ρ y
  apply mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero r) hQ)
  rw [hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : (∏ i : B.NegativeLetterIndex, (1 - R.cartanSliceAdjointEigenvalue B g i *
      Complex.exp (cartanSliceRootForm B e i (1 ⊗ₜ[ℝ] y)))⁻¹) = Q⁻¹ := by
    rw [Finset.prod_inv_distrib]
    unfold Q
    simp only [R.cartanSliceAdjointEigenvalue_mul_cartanSlice B h𝔱 hfix]
    rfl
  rw [geometricExponential, hprod, LinearMap.comp_apply, LinearMap.sub_apply, Complex.exp_sub]
  change κ j * Complex.exp (Λ j (e (1 ⊗ₜ[ℝ] y))) = Complex.exp r * Q *
    (κ j * (Complex.exp (Λ j (e (1 ⊗ₜ[ℝ] y))) / Complex.exp r) * Q⁻¹)
  field_simp

end Langlands.RealReductive.RealReductiveGroup
