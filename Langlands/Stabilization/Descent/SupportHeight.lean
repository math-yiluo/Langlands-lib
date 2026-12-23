import Langlands.Global.AdelicCharacterLog
import Langlands.Global.AdelicLocalDensity
import Mathlib.Algebra.BigOperators.Finprod

/-! # The product formula for the height in MW VI.5.3 (1) -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global Global.AdelicGroupPoints GroupScheme

universe u

namespace SupportHeight

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (χ : rationalCharacters G)

/-- Global character evaluated on a single local component. -/
def localLog (v : Place F) (x : PlaceGroupPoints F G v) : ℝ :=
  characterLog F G (ofPlace F G v x) χ

/-- Coordinates relative to a rational origin. On the complement of `V`
use the chosen representatives of the hyperspecial spaces. -/
def completed (V : Finset (Place F)) (ξ x : ∀ v, PlaceGroupPoints F G v)
    (v : Place F) : ℝ :=
  localLog F G χ v (if v ∈ V then x v else ξ v)

/-- Character coordinate of the affine height in VI.1.1, p. 593. -/
def height (V : Finset (Place F)) (ξ x : ∀ v, PlaceGroupPoints F G v) : ℝ :=
  ∑ᶠ v, completed F G χ V ξ x v

/-- In coordinates `g δ` for a rational origin `δ` inducing `θ`,
the twisted conjugate belongs to `K ξ δ`. -/
def Meets (θ : G ≅ G) (v : Place F) (K : Subgroup (PlaceGroupPoints F G v))
    (ξ x : PlaceGroupPoints F G v) : Prop :=
  ∃ g : PlaceGroupPoints F G v, ∃ k ∈ K,
    g * x * (G.affinePointsTarget θ.hom (placeCompletion F v) g)⁻¹ = k * ξ

end SupportHeight

open SupportHeight

/-- Finite support and vanishing of each invariant character coordinate
of the affine height for a rational point meeting the prescribed compact
cosets up to twisted conjugacy outside the finite set. -/
def SupportHeightStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (θ : G ≅ G) (χ : rationalCharacters G), characterRestrict θ.hom χ = χ →
    ∀ (V : Finset (Place F)) (K : ∀ v, Subgroup (PlaceGroupPoints F G v))
      (ξ : ∀ v, PlaceGroupPoints F G v),
      (∀ v, IsCompact (K v : Set (PlaceGroupPoints F G v))) →
      (∀ᶠ v in cofinite, ξ v ∈ K v) →
      (∀ x, Function.HasFiniteSupport (completed F G χ V ξ x)) ∧
      ∀ γ : RationalGroupPoints F G,
        let x := fun v => atPlace F G v (rational F G γ)
        (∀ v, v ∉ V → Meets F G θ v (K v) (ξ v) (x v)) →
        height F G χ V ξ x = 0

end Langlands.Stabilization.Descent
