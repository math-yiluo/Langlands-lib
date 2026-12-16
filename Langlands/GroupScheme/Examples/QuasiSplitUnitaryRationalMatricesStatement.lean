import Langlands.GroupScheme.Examples.QuasiSplitUnitaryDynamic
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.Shimura.Unitary.HarrisUnitaryPointTopology
import Langlands.LocalField.FiniteExtension

/-! # Rational matrices for the hyperbolic unitary plane -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Algebra
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.GroupScheme.QuasiSplitUnitary

section Coordinates

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsQuadraticExtension F E]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ F (Matrix (Fin 2) (Fin 2) E))
  (c : E ≃ₐ[F] E)

/-- Identify the sections over the identity test object with the unitary elements of
the original matrix algebra. -/
def rationalUnitaryEquiv : rationalPoints (groupScheme b c) ≃* (involution c).unitary :=
  (GaloisPointComparison.rationalCoeffEquiv F (groupScheme b c)).trans
    ((SchemeModel.unitaryAffinePointsEquiv b (involution c)
      (CommAlgCat.of (CommRingCat.of F) F)).trans
      (unitaryEquiv ((involution c).baseChange F) (involution c)
        (Algebra.TensorProduct.lid F _) (by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul r a => simp [baseChange_tmul]
          | add x y hx hy => simp only [map_add, hx, hy])))

/-- The matrix of an actual rational point in the hyperbolic basis. -/
def rationalMatrixCoordinates : rationalPoints (groupScheme b c) →* Matrix (Fin 2) (Fin 2) E :=
  (Units.coeHom _).comp ((involution c).unitary.subtype.comp
    (rationalUnitaryEquiv b c).toMonoidHom)

end Coordinates

/-- The rational points embed as the unitary matrices for the spectral extension topology.
The three subgroup conditions and the cocharacter are read in these same coordinates. -/
def RationalMatricesStatement : Prop :=
  ∀ (F E : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsQuadraticExtension F E]
    (κ : Type u) [Fintype κ] (b : Module.Basis κ F (Matrix (Fin 2) (Fin 2) E))
    (c : E ≃ₐ[F] E), c ≠ AlgEquiv.refl →
    let M := rationalMatrixCoordinates b c
    let T := Over.mk (𝟙 (Spec (CommRingCat.of F)))
    (letI : TopologicalSpace (rationalPoints (groupScheme b c)) :=
        rationalPointTopology F (groupScheme b c).X
     letI := Langlands.LocalField.FiniteExtension.normedField F E
     Topology.IsEmbedding M) ∧
    (∀ m, m ∈ Set.range M ↔ m * adjoint c m = 1) ∧
    (∀ g, M g⁻¹ = adjoint c (M g)) ∧
    (∀ g, g ∈ (diagonal b c).carrier T ↔ M g 0 1 = 0 ∧ M g 1 0 = 0) ∧
    (∀ g, g ∈ (upperUnipotent b c).carrier T ↔
      M g 1 0 = 0 ∧ M g 0 0 = 1 ∧ M g 1 1 = 1) ∧
    (∀ g, g ∈ (lowerUnipotent b c).carrier T ↔
      M g 0 1 = 0 ∧ M g 0 0 = 1 ∧ M g 1 1 = 1) ∧
    (∀ t : rationalPoints (Gm (Spec (CommRingCat.of F))).toGrp,
      let a : F := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F))) t).val
      M (rationalPoints.map (cocharacter b c) t) =
        !![algebraMap F E a, 0; 0, (algebraMap F E a)⁻¹])

end Langlands.GroupScheme.QuasiSplitUnitary
