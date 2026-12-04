import Langlands.Geometry.Building.PinnedChevalleyApartment
import Langlands.Geometry.Building.ApartmentIncidentRootDepth
import Langlands.Geometry.Building.AffineRootSystem

/-! # The affine roots and special point of a split pinning -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building

/-- The levels of an ordinary affine root at the unadjusted split Chevalley point
are exactly the finite field values. In particular, that point is special. -/
def SplitChevalleyAffineRootsStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (C : ChevalleyData p.rootDatum p.base) (M : C.ChevGroup k)
    (ω : AddValuation k (WithTop ℝ)) (order : kˣ → ℝ)
    (horder : ∀ x : kˣ, ω (x : k) = (order x : WithTop ℝ))
    (hvalues : 3 ≤ (Set.range ω).encard),
    letI : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    letI : Mono p.inclusion.hom.hom.left := inferInstance
    let D := p.chevalleyApartment M ω order horder hvalues
    let o := p.chevalleyApartmentOrigin M ω order horder hvalues
    (∀ ψ : D.Apartment →ᵃ[ℝ] ℝ,
      ψ ∈ D.affineRoots ↔
        ∃ a : relativeRoots p.inclusion, ψ.linear = rootForm p.inclusion a ∧
          ∃ x : k, x ≠ 0 ∧ ω x = (ψ o : WithTop ℝ)) ∧
      AffineRootSystem.IsSpecialPoint D.affineRoots o

end Langlands.Geometry.Building
