import Langlands.Algebra.AdjointTransverseCovectorPolynomial
import Langlands.Representation.Archimedean.HarishChandraUnimodular
import Langlands.Representation.Archimedean.RegularAdjointFixedAbelian

/-!
# A polynomial positive on the conormal spaces at regular elements
-/

noncomputable section

open Langlands.Algebra Langlands.Geometry.Manifold MeasureTheory Module
open scoped ContDiff Manifold Nat

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "𝔠" => Module.finBasis ℝ (LieAlgebra.center ℝ 𝔤 : Submodule ℝ 𝔤)

/-- In left-trivialized cotangent coordinates, a single homogeneous polynomial
applies to every regular point of the group. -/
def harishChandraTransverseCovectorPolynomial (hG : IsHarishChandraClass (G := G) I) :
    MvPolynomial (Fin (finrank ℝ 𝔤)) ℝ :=
  letI : LieAlgebra.HasCentralRadical ℝ 𝔤 := ⟨hG.1⟩
  adjointTransverseCovectorPolynomial (𝔟) (𝔠)

theorem harishChandraTransverseCovectorPolynomial_isHomogeneous
    (hG : IsHarishChandraClass (G := G) I) :
    (harishChandraTransverseCovectorPolynomial I hG).IsHomogeneous ((finrank ℝ 𝔤) ! * 2) := by
  let : LieAlgebra.HasCentralRadical ℝ 𝔤 := ⟨hG.1⟩
  exact adjointTransverseCovectorPolynomial_isHomogeneous (𝔟) (𝔠)

theorem eval_harishChandraTransverseCovectorPolynomial_comp_adjoint
    (hG : IsHarishChandraClass (G := G) I) (g : G) (ξ : Module.Dual ℝ 𝔤) :
    MvPolynomial.eval ((𝔟).dualBasis.repr (ξ.comp (groupTangentConjugation I g).toLinearMap))
        (harishChandraTransverseCovectorPolynomial I hG) =
      MvPolynomial.eval ((𝔟).dualBasis.repr ξ) (harishChandraTransverseCovectorPolynomial I hG) := by
  let : LieAlgebra.HasCentralRadical ℝ 𝔤 := ⟨hG.1⟩
  exact eval_adjointTransverseCovectorPolynomial_comp_equiv (𝔟) (𝔠)
    (groupTangentConjugationLieEquiv I g)
    (groupTangentConjugation_eq_self_of_mem_center I hG.2.2.1 g) ξ

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The polynomial is positive on every nonzero conormal covector to the
conjugacy orbit at a Harish-Chandra regular element. -/
theorem eval_harishChandraTransverseCovectorPolynomial_pos
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    (g : G) (hg : IsHarishChandraRegular I g) {ξ : Module.Dual ℝ 𝔤}
    (hξ : ξ ∈ (LinearMap.range (conjugationDifference I g)).dualAnnihilator) (hξ0 : ξ ≠ 0) :
    0 < MvPolynomial.eval ((𝔟).dualBasis.repr ξ) (harishChandraTransverseCovectorPolynomial I hG) := by
  let : LieAlgebra.HasCentralRadical ℝ 𝔤 := ⟨hG.1⟩
  obtain ⟨hsplit, habelian⟩ := hasSplitAbelianAdjointFixedSpace_of_isHarishChandraRegular I hG μ g hg
  refine eval_adjointTransverseCovectorPolynomial_pos (𝔟) (𝔠)
    (groupTangentConjugationLieEquiv I g⁻¹)
    (groupTangentConjugation_eq_self_of_mem_center I hG.2.2.1 g⁻¹) hsplit ?_ hξ hξ0
  intro x y hx hy
  exact habelian x y (sub_eq_zero.mpr hx) (sub_eq_zero.mpr hy)

end Langlands.Archimedean
