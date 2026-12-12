import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter
import Langlands.Representation.RealReductive.RegularCartanTensorProjection

/-! # Weyl orbit projection on a regular Cartan slice -/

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

/-- The central character on the original group Lie algebra with parameter in
 the dual of the Cartan in exponential chart coordinates. -/
def cartanSliceParameterCharacter (h𝔱 : R.IsCartanSubalgebra 𝔱) (Λ : H →ₗ[ℂ] ℂ) :
    R.envelopingCenter →ₐ[ℂ] ℂ :=
  (highestWeightParameterCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) Λ).comp
    (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv).toAlgHom

theorem cartanSliceParameterCharacter_eq_iff (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (Λ Λ' : H →ₗ[ℂ] ℂ) :
    R.cartanSliceParameterCharacter h𝔱 Λ = R.cartanSliceParameterCharacter h𝔱 Λ' ↔
      ∃ s : rootReflectionGroup H, s.val Λ = Λ' := by
  rw [← highestWeightParameterCharacter_eq_iff (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)]
  constructor
  · intro h
    apply AlgHom.ext
    intro z
    obtain ⟨y, rfl⟩ := (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv).surjective z
    exact DFunLike.congr_fun h y
  · intro h
    unfold cartanSliceParameterCharacter
    rw [h]

theorem cartanSliceHighestWeightCharacter_eq_parameter (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {X₀ : H} (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    (ν : H →ₗ[ℂ] ℂ) :
    R.cartanSliceHighestWeightCharacter h𝔱 B ν =
      R.cartanSliceParameterCharacter h𝔱 (ν + C.rho X₀) := by
  apply AlgHom.ext
  intro z
  rw [R.cartanSliceHighestWeightCharacter_eq_verma h𝔱 hX B]
  have he := highestWeightParameterCharacter_eq_verma (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)
    hX C (ν + C.rho X₀) (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  rw [add_sub_cancel_right] at he
  exact he.symm

set_option maxHeartbeats 600000 in
/-- The central selector for tensoring with a weight `μ` tests membership
of the shifted parameter in the target Weyl orbit. -/
theorem cartanSliceHighestWeightCharacter_shift_eq_iff (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {X₀ : H} (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H)
    (Λ μ Λ' : H →ₗ[ℂ] ℂ) :
    R.cartanSliceHighestWeightCharacter h𝔱 B (Λ - C.rho X₀ + μ) =
      R.cartanSliceParameterCharacter h𝔱 Λ' ↔
      ∃ s : rootReflectionGroup H, s.val (Λ + μ) = Λ' := by
  rw [R.cartanSliceHighestWeightCharacter_eq_parameter h𝔱 hX B C,
    show Λ - C.rho X₀ + μ + C.rho X₀ = Λ + μ by abel]
  exact R.cartanSliceParameterCharacter_eq_iff h𝔱 _ _

end Langlands.RealReductive.RealReductiveGroup
