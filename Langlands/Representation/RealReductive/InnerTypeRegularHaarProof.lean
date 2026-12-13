import Langlands.Representation.RealReductive.InnerTypeRegularHaarStatement
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

noncomputable section

open Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ R.lieAlgebra)

open private weylDiscriminantCoefficients_eq_coeff from
  Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

theorem ae_isRegular_of_innerType (hI : R.IsInnerType) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : ∀ᵐ g ∂μ, R.IsRegular g := by
  have := R.t2Space
  have := R.secondCountableTopology
  have hd (x : G) : adjointGeneralizedFixedDimension I x =
      (R.adjointDifference x).charpoly.natTrailingDegree := by
    rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree]
    congr 1
    ext j
    rw [← weylDiscriminantCoefficients_eq_coeff R,
      R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
  obtain ⟨X, hX⟩ := R.dense_lieRegularSet.nonempty
  obtain ⟨t, ht⟩ := (R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX).exists
  have hae : ∀ᵐ g ∂μ, IsHarishChandraRegular I g :=
    ae_iff.mpr (measure_zero_not_isHarishChandraRegular_of_harishChandraClass I
      (R.isHarishChandraClass hI) μ)
  filter_upwards [hae] with g hg
  have hle := hg (R.exp (t • X))
  rw [hd, hd, ht] at hle
  rw [IsRegular, R.weylDiscriminant_eq_coeff_adjointDifference_at_rank,
    ← le_antisymm hle (R.rank_le_natTrailingDegree_of_innerType hI g)]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (R.adjointDifference g).charpoly_monic.ne_zero

end RealReductiveGroup

theorem innerTypeRegularHaar : InnerTypeRegularHaarStatement R := by
  intro hI
  constructor
  · intro _ _ μ hμ
    exact R.ae_isRegular_of_innerType hI μ
  · intro _ _ μ hμ
    exact ((R.zeroReductive hI).ae_isRegular_of_innerType (R.zeroReductive_isInnerType hI) μ).mono
      fun x hx => (R.isRegular_zeroReductive_iff hI x).mp hx

end Langlands.RealReductive
