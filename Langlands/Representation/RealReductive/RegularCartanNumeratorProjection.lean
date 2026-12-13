import Langlands.Representation.RealReductive.RegularCartanOrbitProjection
import Langlands.Representation.RealReductive.RegularCartanNumerator

/-! # Tensor projection of the germ of a Cartan numerator -/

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

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {J : Type i} [Fintype J] {K : Type j} [Fintype K]

/-- Coefficient for the product of a numerator term and a tensor basis
weight, selected by the target Weyl orbit. -/
def projectedCartanCoefficient (g : G) (Λ : J → H →ₗ[ℂ] ℂ) (κ : J → ℂ)
    (b : Module.Basis K ℂ F.Space) (wt : K → 𝔱 →ₗ[ℝ] ℂ) (Λ' : H →ₗ[ℂ] ℂ) (p : J × K) : ℂ :=
  if ∃ s : rootReflectionGroup H, s.val (Λ p.1 + R.cartanSliceForm 𝔱 (wt p.2)) = Λ'
  then κ p.1 * b.coord p.2 (F.action g (b p.2)) else 0

private theorem cartanSliceRestrictForm_shift (Λ : H →ₗ[ℂ] ℂ) (μ : 𝔱 →ₗ[ℝ] ℂ) (x : 𝔱) :
    R.cartanSliceRestrictForm 𝔱 (Λ + R.cartanSliceForm 𝔱 μ) x =
      R.cartanSliceRestrictForm 𝔱 Λ x + μ x := by
  change (Λ + R.cartanSliceForm 𝔱 μ) (R.cartanSliceEquiv 𝔱 (1 ⊗ₜ[ℝ] x)) =
    Λ (R.cartanSliceEquiv 𝔱 (1 ⊗ₜ[ℝ] x)) + μ x
  rw [LinearMap.add_apply, R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]

omit [FiniteDimensional ℂ F.Space] [Fintype K] in
private theorem coord_action_mul_cartanSlice (b : Module.Basis K ℂ F.Space)
    (wt : K → 𝔱 →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) = Complex.exp (wt i y) • b i)
    (g : G) (x : 𝔱) (i : K) :
    b.coord i (F.action (g * R.cartanSlice 𝔱 x) (b i)) =
      Complex.exp (wt i x) * b.coord i (F.action g (b i)) := by
  rw [map_mul, mul_apply_eq_comp, hwt, map_smul, map_smul, smul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- Tensoring and projecting a local Cartan numerator adds the tensor
weights and retains the coefficients in the chosen Weyl orbit. -/
theorem cartanSliceNumerator_of_isLocalTensorCharacterDerivative
    (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsCartanSubalgebra 𝔱) {X₀ : H}
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    {g : G} (hg : R.IsRegular g) (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {θ : R.zeroGroup → ℂ} {Θ : G → ℂ} {z : R.envelopingCenter}
    (hderiv : IsLocalTensorCharacterDerivative F θ z Θ)
    (hclass : IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g)
    (Λ : J → H →ₗ[ℂ] ℂ) (κ : J → ℂ)
    (hexp : R.HasCartanSliceNumerator B (C.rho X₀) g (θ ∘ (R.fullSliceEquiv h₀).symm) Λ κ)
    (b : Module.Basis K ℂ F.Space) (wt : K → 𝔱 →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) = Complex.exp (wt i y) • b i)
    (Λ' : H →ₗ[ℂ] ℂ) (hz : R.cartanSliceParameterCharacter h𝔱 Λ' z = 1)
    (hselect : ∀ j i, R.cartanSliceParameterCharacter h𝔱 (Λ j + R.cartanSliceForm 𝔱 (wt i)) ≠
      R.cartanSliceParameterCharacter h𝔱 Λ' →
      R.cartanSliceParameterCharacter h𝔱 (Λ j + R.cartanSliceForm 𝔱 (wt i)) z = 0) :
    R.HasCartanSliceNumerator B (C.rho X₀) g Θ
      (fun p : J × K => Λ p.1 + R.cartanSliceForm 𝔱 (wt p.2))
      (R.projectedCartanCoefficient (F := F) g Λ κ b wt Λ') := by
  have hs (j : J) (i : K) : R.cartanSliceHighestWeightCharacter h𝔱 B
        (Λ j - C.rho X₀ + R.cartanSliceForm 𝔱 (wt i)) ≠ R.cartanSliceParameterCharacter h𝔱 Λ' →
      R.cartanSliceHighestWeightCharacter h𝔱 B
        (Λ j - C.rho X₀ + R.cartanSliceForm 𝔱 (wt i)) z = 0 := by
    rw [R.cartanSliceHighestWeightCharacter_eq_parameter h𝔱 hX B C,
      show Λ j - C.rho X₀ + R.cartanSliceForm 𝔱 (wt i) + C.rho X₀ =
        Λ j + R.cartanSliceForm 𝔱 (wt i) by abel]
    exact hselect j i
  obtain ⟨U, hU, hgU, hu⟩ := hclass
  have hc : Continuous (fun x : 𝔱 => g * R.cartanSlice 𝔱 x) :=
    continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
  have ht : Tendsto (fun x : 𝔱 => g * R.cartanSlice 𝔱 x) (𝓝 0) (𝓝 g) := by
    simpa only [R.cartanSlice_zero, mul_one] using hc.tendsto 0
  filter_upwards [R.eventually_cartanSliceNumerator_mul_cartanSlice B h𝔱 hexp,
    R.eventually_isRegular_mul_cartanSlice 𝔱 hg, ht.eventually (hU.mem_nhds hgU)] with x hx hreg hxU
  have hf := R.adjoint_mul_cartanSlice_fixes h𝔱 hfix x
  have he := R.geometricExpansion_of_cartanSliceNumerator B h𝔱 hreg hf hx
  have hp := R.mul_cartanSliceDenominator_of_isLocalTensorCharacterDerivative h₀ h𝔱 hX B hreg hf
    hderiv ⟨U, hU, hxU, hu⟩ (fun j => Λ j - C.rho X₀) _ he b wt hwt _ hz hs
  rw [mul_assoc, mul_comm _ (Θ _), hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [projectedCartanCoefficient, R.cartanSliceRestrictForm_shift, Complex.exp_add,
    R.coord_action_mul_cartanSlice b wt hwt,
    if_congr (R.cartanSliceHighestWeightCharacter_shift_eq_iff h𝔱 hX B C _ _ _) rfl rfl]
  split
  · field_simp
  · simp

end Langlands.RealReductive.RealReductiveGroup
