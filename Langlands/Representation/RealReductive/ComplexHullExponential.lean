import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.ConnectedRealPointsComplexHull
import Langlands.Representation.RealReductive.CompactCartan

/-! # Exponentials in the complex hull -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup Langlands.ComplexUnitZariskiClosure NormedSpace

open private complexHullLie complexHullLie_smul complexLieInclusion complexLieInclusion_injective
  complexLieInclusion_lie conjugation_exp_intertwines map_expUnit_includeRight realComponentImage
  complexConjugation instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (j : A →ₐ[ℝ] B)))

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B

/-- The complexified Lie algebra included in the complexification of the ambient algebra. -/
def complexLieToAmbient : R.complexLieAlgebra →ₗ[ℂ] B :=
  complexLieInclusion R

theorem complexLieToAmbient_injective : Function.Injective R.complexLieToAmbient :=
  complexLieInclusion_injective R

@[simp] theorem complexLieToAmbient_tmul (z : ℂ) (X : R.lieAlgebra) :
    R.complexLieToAmbient (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] (X : A) :=
  LinearMap.baseChange_tmul _ _ _

private theorem includeRight_mem_complexHullLie (X : R.lieAlgebra) :
    j (X : A) ∈ complexHullLie R := by
  change ∀ t : ℝ, expUnit B (t • j (X : A)) ∈ R.complexHull
  intro t
  rw [← map_smul j, ← map_expUnit_includeRight]
  change jˣ (expUnit A (↑(t • X : R.lieAlgebra) : A)) ∈ R.complexHull
  rw [← R.toUnits_exp (t • X)]
  let jG (g : G) : R.hull := ⟨R.toUnits g, R.toUnits_mem_hull g⟩
  have hjG : Continuous jG := R.isEmbedding.continuous.subtype_mk _
  have h1 : jG (1 : G) = 1 := Subtype.ext (map_one R.toUnits)
  have hc : jG (R.exp (t • X)) ∈ Subgroup.connectedComponentOfOne R.hull := by
    change jG (R.exp (t • X)) ∈ connectedComponent (1 : R.hull)
    rw [← h1]
    exact hjG.mapsTo_connectedComponent 1 (R.exp_mem_connectedComponentOfOne (t • X))
  have hm : jˣ (R.toUnits (R.exp (t • X))) ∈ realComponentImage R :=
    ⟨jG (R.exp (t • X)), hc, rfl⟩
  exact subset_locus (Module.Basis.baseChange ℂ (Module.finBasis ℝ A))
    (realComponentImage R : Set Bˣ) hm

private theorem complexLieToAmbient_mem_complexHullLie (X : R.complexLieAlgebra) :
    R.complexLieToAmbient X ∈ complexHullLie R := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [R.complexLieToAmbient_tmul]
    have he : z ⊗ₜ[ℝ] (X : A) = z • j (X : A) := by
      rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    exact complexHullLie_smul R z (R.includeRight_mem_complexHullLie X)
  | add X Y hX hY =>
    rw [map_add]
    exact (complexHullLie R).add_mem hX hY

/-- The exponential of a complexified Lie algebra vector as a unit in the complexified
ambient algebra. -/
def complexExp (X : R.complexLieAlgebra) : Bˣ :=
  expUnit B (R.complexLieToAmbient X)

/-- The complexified Lie algebra exponentiates into the complex hull. -/
theorem complexExp_mem_complexHull (X : R.complexLieAlgebra) :
    R.complexExp X ∈ R.complexHull := by
  have h : ∀ t : ℝ, expUnit B (t • R.complexLieToAmbient X) ∈ R.complexHull :=
    R.complexLieToAmbient_mem_complexHullLie X
  simpa only [complexExp, one_smul] using h 1

@[simp] theorem complexExp_one_tmul (X : R.lieAlgebra) :
    R.complexExp ((1 : ℂ) ⊗ₜ[ℝ] X) = jˣ (R.toUnits (R.exp X)) := by
  rw [R.toUnits_exp, map_expUnit_includeRight, complexExp, R.complexLieToAmbient_tmul]
  rfl

@[simp] theorem complexExp_neg (X : R.complexLieAlgebra) :
    R.complexExp (-X) = (R.complexExp X)⁻¹ := by
  apply Units.ext
  simp only [complexExp, coe_expUnit, coe_expUnit_inv, map_neg]

theorem complexExp_add_of_lie_eq_zero {X Y : R.complexLieAlgebra} (h : ⁅X, Y⁆ = 0) :
    R.complexExp (X + Y) = R.complexExp X * R.complexExp Y := by
  apply Units.ext
  simp only [complexExp, coe_expUnit, map_add, Units.val_mul]
  apply exp_add_of_commute'
  have he := complexLieInclusion_lie R X Y
  rw [h, map_zero] at he
  exact sub_eq_zero.mp he.symm

/-- Ambient conjugation by the complex exponential acts by the adjoint exponential. -/
theorem complexLieToAmbient_expAd (X Y : R.complexLieAlgebra) :
    R.complexLieToAmbient (expAd R.complexLieAlgebra X Y) =
      (R.complexExp X : B) * R.complexLieToAmbient Y * (↑(R.complexExp X)⁻¹ : B) :=
  (conjugation_exp_intertwines R X Y).symm

/-- Transport a complex exponential by conjugation by another complex exponential. -/
theorem complexExp_expAd (X Y : R.complexLieAlgebra) :
    R.complexExp (expAd R.complexLieAlgebra X Y) =
      R.complexExp X * R.complexExp Y * (R.complexExp X)⁻¹ := by
  apply Units.ext
  change NormedSpace.exp (R.complexLieToAmbient (expAd R.complexLieAlgebra X Y)) =
    (R.complexExp X : B) * NormedSpace.exp (R.complexLieToAmbient Y) * (↑(R.complexExp X)⁻¹ : B)
  rw [R.complexLieToAmbient_expAd, exp_units_conj]

/-- Complex exponential commutes with coefficient conjugation on pure tensors. -/
theorem complexExp_conj_tmul (z : ℂ) (X : R.lieAlgebra) :
    Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom
        (R.complexExp (z ⊗ₜ[ℝ] X)) =
      R.complexExp ((starRingEnd ℂ z) ⊗ₜ[ℝ] X) := by
  apply Units.ext
  change complexConjugation A (NormedSpace.exp (R.complexLieToAmbient (z ⊗ₜ[ℝ] X))) =
    NormedSpace.exp (R.complexLieToAmbient ((starRingEnd ℂ z) ⊗ₜ[ℝ] X))
  let : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  rw [map_exp (complexConjugation A) (complexConjugation A).toLinearMap.continuous_of_finiteDimensional,
    R.complexLieToAmbient_tmul, R.complexLieToAmbient_tmul]
  simp [complexConjugation]

end Langlands.RealReductive.RealReductiveGroup
