import Langlands.Stabilization.Geometric.Descent.StableTranslation
import Langlands.Stabilization.Geometric.Descent.StableComponentRatio
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-! # Rational lifts within one stable class of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open Geometric.Descent
open TwistedElliptic (geometricPoint)
set_option autoImplicit false
universe u

/-- Rational classes in the geometric class of `x` projecting to the
rational class of `y`. For semisimple `x` the derived hypothesis of the
z-extension makes the geometric condition the stable condition. -/
abbrev ZLiftFibre {F : Type u} [Field F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    (p : H ⟶ G) (x : rationalPoints H) (y : rationalPoints G) :=
  {c : ConjClasses (rationalPoints H) // ∃ a : rationalPoints H, ConjClasses.mk a = c ∧
    IsConj (geometricPoint x) (geometricPoint a) ∧ IsConj (rationalPoints.map p a) y}

/-- The rational and stable component denominators differ by precisely
 the number of rational lifts in a fixed stable class. -/
def ZLiftFibreStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : IsZExtension i p),
    Function.Surjective (rationalPoints.map p) ∧
    (∀ x : rationalPoints H, SemisimplePoint.IsSemisimple (rationalPoints.map p x) ↔
      SemisimplePoint.IsSemisimple x) ∧
    ∀ x : rationalPoints H, SemisimplePoint.IsSemisimple x →
      IsConnectedReductive (fullCentralizer h.source_reductive x).group ∧
      ∀ y : rationalPoints G, SemisimplePoint.IsSemisimple y →
        let B := StableComponents h.target_reductive y
        let A := RationalComponents h.target_reductive y
        let D := (componentMap h.target_reductive y).range
        let L := ZLiftFibre p x y
        Finite L ∧
        (StableConjugate h.target_reductive (rationalPoints.map p x) y ↔ Nonempty L) ∧
        (Nonempty L → ∃ a : rationalPoints H, rationalPoints.map p a = y ∧
          IsConj (geometricPoint x) (geometricPoint a)) ∧
        ∀ a : rationalPoints H, rationalPoints.map p a = y →
          IsConj (geometricPoint x) (geometricPoint a) →
          (∃ (e : B ≃* extendedClassStabilizer h.central a (AlgebraicClosure F))
            (u : B ⧸ D ≃ L), ∀ d : B,
              (u (QuotientGroup.mk d)).val = ConjClasses.mk (rationalPoints.map i (e d).val * a)) ∧
          Nat.card L * Nat.card A = Nat.card B ∧
          ∀ v : ℂ, (∑ᶠ _ : L, (Nat.card B : ℂ)⁻¹ * v) = (Nat.card A : ℂ)⁻¹ * v

end Langlands.Stabilization.Singular
