import Langlands.Cohomology.ArtinComparison.CocycleAffineBundleHolomorphic
import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-!
# Cartan section lifting on products with polydiscs

For finite coordinate types `κ` and `ι`, the complex points of the relative affine space
`affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)` over complex affine space form the complex manifold
`ℂ^κ × ℂ^ι`. Let `Δ ⊆ ℂ^ι` be an open coordinate polydisc of positive radius. The inverse image
`ℂ^κ × Δ` of `Δ` under the projection is a Stein manifold, and Cartan's Theorem B makes every
epimorphism of coherent holomorphic modules surjective on sections over it.
`ComplexCartanPolydiscSectionLiftingStatement` states this surjectivity.

The coordinate product topology enters through `complexAffineCoordinateHomeomorph`, which
identifies the complex points of affine space with `ι → ℂ` by evaluating the polynomial
variables. The polydisc `complexAffinePolydisc` is the inverse image of a ball for the
supremum metric on `ι → ℂ`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- Affine space with coordinates `ι` over the complex base point. -/
abbrev complexAffineSpaceOfCoordinates (ι : Type) : Over (Spec (.of ℂ)) :=
  affineSpaceOver ι complexBasePoint

/-- The homeomorphism from the complex points of affine space to the coordinate product
`ι → ℂ` with its product topology. It identifies affine space with the spectrum of the
polynomial ring, a point of the spectrum with a `ℂ`-algebra map out of the polynomial ring,
and such a map with its values on the variables. -/
def complexAffineCoordinateHomeomorph (ι : Type) :
    complexPoints (complexAffineSpaceOfCoordinates ι) ≃ₜ (ι → ℂ) := by
  let e : ringTest ℂ (MvPolynomial ι ℂ) ≅ complexAffineSpaceOfCoordinates ι :=
    Over.isoMk (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).symm (by
      change (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv ≫
        ((𝔸(ι; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) ≫ 𝟙 _) = _
      rw [Category.comp_id, AffineSpace.SpecIso_inv_over]
      rfl)
  letI : IsAffine complexBasePoint.left := inferInstanceAs (IsAffine (Spec (.of ℂ)))
  change @Homeomorph (RingPoint ℂ (complexAffineSpaceOfCoordinates ι) ℂ) (ι → ℂ)
    (schemePointTopology ℂ (complexAffineSpaceOfCoordinates ι) ℂ) inferInstance
  rw [schemePointTopology_eq_affine]
  exact (affineSchemePointIsoHomeomorph ℂ ℂ e.symm).trans
    ((affineSchemePointHomeomorph ℂ (ringTest ℂ (MvPolynomial ι ℂ)) ℂ).trans
      ((AlgPoint.congr (spectrumCoordinateAlgEquiv ℂ (MvPolynomial ι ℂ))).trans
        (AlgPoint.polynomialPointHomeomorph (R := ℂ) (S := ℂ) ι)))

/-- The open coordinate polydisc with common radius `r` and centre `c`: the inverse image under
`complexAffineCoordinateHomeomorph` of the ball of radius `r` for the supremum metric on
`ι → ℂ`. -/
def complexAffinePolydisc (ι : Type) [Fintype ι] (c : complexPoints (complexAffineSpaceOfCoordinates ι))
    (r : ℝ) : Opens (complexPoints (complexAffineSpaceOfCoordinates ι)) :=
  ⟨complexAffineCoordinateHomeomorph ι ⁻¹'
      Metric.ball (complexAffineCoordinateHomeomorph ι c) r,
    Metric.isOpen_ball.preimage (complexAffineCoordinateHomeomorph ι).continuous⟩

/-- Cartan's Theorem B in its section-lifting form on the product of a complex affine space
with an open coordinate polydisc. The modules are sheaves of modules over the scalar holomorphic
sheaf of the relative affine space `affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)`, and the sections
are taken over the inverse image of `complexAffinePolydisc ι c r` under the projection
`affineSpaceOverProj`. -/
def ComplexCartanPolydiscSectionLiftingStatement : Prop :=
  ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (c : complexPoints (complexAffineSpaceOfCoordinates ι))
    (r : ℝ), 0 < r →
    ∀ {G F : SheafOfModules.{0} (complexHolomorphicRings
        (affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)))}
      (p : G ⟶ F), G.IsCoherent → F.IsCoherent → Epi p →
        Function.Surjective (p.val.app (op ((Opens.map
          (complexPointMap (affineSpaceOverProj κ (complexAffineSpaceOfCoordinates ι)))).obj
          (complexAffinePolydisc ι c r))))

end Langlands.Cohomology.ArtinComparison
