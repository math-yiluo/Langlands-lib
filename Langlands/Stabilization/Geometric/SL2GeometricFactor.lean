import Langlands.Stabilization.Geometric.RelativePlaces
import Langlands.GroupScheme.SpecialLinearBinaryDiagonal

/-! # The splitting places and Weyl factor of the diagonal torus in split SL₂ -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open SpecialLinear.BinaryUpper

universe u

namespace Langlands.Stabilization.Geometric

/-- Points of the determinant-one diagonal torus. -/
def sl2Diagonal (A : Type u) [CommRing A] :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) :=
  (diagonalMatrixHom (A := A)).range

/-- The order of the rational normalizer modulo the torus. -/
def sl2WeylOrder (F : Type u) [Field F] : ℕ :=
  (sl2Diagonal F).relIndex (Subgroup.normalizer (sl2Diagonal F))

/-- Specialization of the place and Weyl data of the geometric splitting sums. -/
def SL2GeometricFactor : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (V : Finset (Place F)),
    geometricPlaces V (diagonalInclusion (CommRingCat.of F)) =
      V.filter (fun v => v.isRight) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 2) F, g ∈ Subgroup.normalizer (sl2Diagonal F) →
      ∀ (A : Type u) [CommRing A]
      [Algebra F A], Matrix.SpecialLinearGroup.map (algebraMap F A) g ∈
        Subgroup.normalizer (sl2Diagonal A)) ∧
    sl2WeylOrder F = 2 ∧ (sl2WeylOrder F : ℂ)⁻¹ = 1 / 2

end Langlands.Stabilization.Geometric
