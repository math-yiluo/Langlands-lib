import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentCochains
import Langlands.AlgebraicGeometry.AffineCechDeRhamHodgeDegreeTwo

/-! # Tangent evaluation on the overlap part of degree-two Hodge classes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard.DualNumberThickening

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  {g : Y ⟶ Spec (CommRingCat.of k)} (a : thickening f ⟶ Y) (ha : a ≫ g = projection f ≫ f)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  (α : U.I₀ → V.I₀) (hα : ∀ i, projection f ⁻¹ᵁ coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))

/-- Tangent evaluation of a positive-form degree-two cocycle gives a function
Čech cocycle. -/
def tangentOverlapCocycle (x : cocyclesTwo g V) (hx : x.val.1 = 0) :
    structureCocycles f U :=
  ⟨tangentCochainEvaluation a ha U V α hα 1 x.val.2.1, by
    rw [LinearMap.mem_ker, cechD_tangentCochainEvaluation,
      cechD_overlapForms_of_fst_zero g V x hx, map_zero]⟩

variable [Smooth g] [IsSeparated g] [Finite V.I₀]

/-- The evaluated function class depends only on the total degree-two class
when represented by cocycles with zero function component. -/
theorem tangentOverlapClass_eq_of_degreeTwo_class_eq
    (hsurj : Function.Surjective (toStructureH1 g V))
    (x y : cocyclesTwo g V) (hx : x.val.1 = 0) (hy : y.val.1 = 0)
    (h : (boundariesTwo g V).mkQ x = (boundariesTwo g V).mkQ y) :
    (structureBoundaries f U).mkQ (tangentOverlapCocycle a ha U V α hα x hx) =
      (structureBoundaries f U).mkQ (tangentOverlapCocycle a ha U V α hα y hy) := by
  obtain ⟨b, hb⟩ := exists_form_boundary_of_eq_degreeTwo_class g V hsurj x y hx hy h
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨tangentCochainEvaluation a ha U V α hα 0 b, Subtype.ext ?_⟩
  change cechD U (functions f) 0 (tangentCochainEvaluation a ha U V α hα 0 b) =
    tangentCochainEvaluation a ha U V α hα 1 x.val.2.1 -
      tangentCochainEvaluation a ha U V α hα 1 y.val.2.1
  rw [cechD_tangentCochainEvaluation, hb, map_sub]

end Langlands.AlgebraicGeometry.AffineCechDeRham
