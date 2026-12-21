import Langlands.Endoscopy.Weighted.FacetBase
import Langlands.Endoscopy.Weighted.LeadingDiscriminant

/-! # Support of a toral sum in a geometric Lie filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (C : Chart R P)

local notation "Ω" => SeparableClosure F

/-- The stabilizer of the geometric Lie filtration, including central translations. -/
def Chart.splitStabilizer (v : ToralPoint D ℚ) : Subgroup (GeometricLie.Points Ω C.G) where
  carrier := {g | ∀ d X, C.splitBound v d (adjoint C.G Ω g X) ↔ C.splitBound v d X}
  one_mem' := by intro d X; simp
  mul_mem' := by
    intro g h hg hh d X
    rw [map_mul]
    exact (hg d _).trans (hh d X)
  inv_mem' := by
    intro g hg d X
    have e := hg d (adjoint C.G Ω g⁻¹ X)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
    exact e.symm

/-- If a toral sum has depth at least `d` at a translated geometric position,
its leading centralizer can move the position there up to equality of all Lie bounds. -/
def LeadingAbsoluteStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) (W : Words R), C.FromWords W →
    IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k) →
    ∀ {Z₀ X₀ : ToralPoint D B.tameField} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)},
      LeadingPair P.graded R Z₀ X₀ d Z →
    ∀ (v : ToralPoint D ℚ) (g : GeometricLie.Points (SeparableClosure F) C.G),
      let z := C.expand (B.geometricPoint Z₀, 0)
      let x := C.expand (B.geometricPoint (Z₀ + X₀), 0)
      C.splitBound v d (adjoint C.G (SeparableClosure F) g⁻¹ x) →
      ∃ h : GeometricLie.Points (SeparableClosure F) C.G,
        adjoint C.G (SeparableClosure F) h z = z ∧ h⁻¹ * g ∈ C.splitStabilizer v

end Langlands.Endoscopy.Weighted.Facet
