import Langlands.Endoscopy.Weighted.DiagramGeometricExp

/-! # The exponential on the rational points of a geometric class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted RationalLie CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology
open scoped GeometricLie

universe u

/-- The logarithm step of Waldspurger §5.4 (2). On these two geometric
classes the exponential matches rational points, integral supports and
individual rational conjugators. -/
def StableLogClassesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (D : GroupScheme (Spec (CommRingCat.of F))) (hD : IsConnectedReductive D)
    (N : IntegralModel ↥𝒪[F] F D), IsReductive N.group →
    letI : IsAffineHom D.X.hom := hD.isAffineHom
    letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
    letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
    WaldspurgerGroupBound F D →
    ∀ (Y : Space D) (v : rationalPoints D), IsTopNilpotent D Y → IsLieExponential D Y v →
    let j := twistRationalMap F D
    let e := fun X => (GeometricLie.extend (SeparableClosure F) D X).val
    let A := CommAlgCat.of F (SeparableClosure F)
    let S := {X : Space D | ∃ a : D.affinePoints A, a⁻¹ • e Y = e X}
    let T := {w : rationalPoints D | ∃ a, a⁻¹ * j v * a = j w}
    ∃ f : Space D → rationalPoints D, f Y = v ∧ Set.BijOn f S T ∧
      (∀ X ∈ S, IsTopNilpotent D X ∧ IsLieExponential D X (f X) ∧
        IsTopUnipotent (residueChar F) (f X) ∧ (X ∈ lattice N ↔ f X ∈ N.integralPoints)) ∧
      ∀ X ∈ S, ∀ Z ∈ S, ∀ a : rationalPoints D, a⁻¹ • X = Z ↔ a⁻¹ * f X * a = f Z

end Langlands.Endoscopy.Transfer.UnitLemma
