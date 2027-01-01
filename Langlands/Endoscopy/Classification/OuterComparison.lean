import Langlands.Endoscopy.Classification.OrderedOuterLine
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-! # Moving determinants and ordered weights for the outer line -/
noncomputable section
namespace Langlands.Endoscopy.Classification.OuterLine
open Matrix
universe u
variable {F : Type u} [Field F]

def tangent (h d x y z t : F) : Mat F :=
  !![h,x,y,0; z,d,0,-y; t,0,-d,-x; 0,-t,-z,-h]

def target (a : Fˣ) := !![(a : F),0; 0,(a : F)⁻¹]
def traceless (h x y : F) := !![h,x; y,-h]

def displacement (a u : Fˣ) : Matrix (Fin 2) (Fin 2) F :=
  1 - !![0,(a : F) * (u : F)⁻¹; (a : F) * (u : F),0]

def targetDet (a : Fˣ) : F := (1 - (a : F)^2) * (1 - ((a : F)⁻¹)^2)

def sourceDet (a u : Fˣ) : F := (1 - (-1 : F)) * (displacement a u).det *
  (displacement a⁻¹ u⁻¹).det

/-- The relative character model on the split Levi torus, allowing
independent initial absolute values and arbitrary measured row scales. -/
def OuterComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (a u : Fˣ),
    (∀ X : Mat F, Xᵀ * form F + form F * X = 0 ↔
      ∃ h d x y z t, X = tangent h d x y z t) ∧
    (∀ h d x y z t, point a u * tangent h d x y z t =
      tangent h (-d) ((a : F) * (u : F)⁻¹ * y) ((a : F) * (u : F) * x)
        ((a : F)⁻¹ * (u : F) * t) ((a : F)⁻¹ * (u : F)⁻¹ * z) * point a u) ∧
    (∀ h x y, target a * traceless h x y =
      traceless h ((a : F)^2 * x) (((a : F)⁻¹)^2 * y) * target a) ∧
    sourceDet a u = 2 * targetDet a ∧
    ((a : F)^2 ≠ 1 → targetDet a ≠ 0 ∧
      (∀ v : AbsoluteValue F ℝ, Real.sqrt (v (sourceDet a u)) / Real.sqrt (v (targetDet a)) =
        Real.sqrt (v 2)) ∧
      ∀ g : Mat F, (gᵀ * form F * g = form F ∧ g.det = 1 ∧ point a u * g = g * point a u) ↔
        ∃ z r : Fˣ, r^2 = 1 ∧ g = torus z r) ∧
    ∀ (ρ : Fˣ × Fˣ →* ℂˣ), (∀ r, ρ (1,r^2) = 1) →
      ∀ (cG cL kG kL : ℂˣ) (b v z r : Fˣ) (n : ℕ),
        let G := fun x y => cG * ρ (x,y)
        let L := fun x y => cL * ρ (x,y)
        let A := G b v / L b v
        (kL * (A * L a u) = kL / kG * (kG * G a (r^2 * u)) ∧ kL = kL / kG * kG) ∧
        (kG * G (z^n * a) (r^2 * u) = ρ (z,1)^n * (kG / kL) * (kL * (A * L a u)) ∧
          kG = (kG / kL) * kL)

end Langlands.Endoscopy.Classification.OuterLine
