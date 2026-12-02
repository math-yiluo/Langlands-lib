import Langlands.Geometry.Building.SplitChevalleyApartment
import Langlands.Geometry.Building.CrossTorusApartment
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates

/-! # The valuation apartment with its split pinning origin -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Geometry.Building Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.GroupScheme.SplitPinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : Mono p.inclusion.hom.hom.left := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  infer_instance

local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
local instance : p.rootDatum.IsReduced := p.isReduced

variable {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup k)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth
local instance : Mono M.t.hom.hom.left := by
  let : IsClosedImmersion M.t.hom.hom.left := M.isMaximalTorus.2.1
  infer_instance

variable (ω : AddValuation k (WithTop ℝ)) (order : kˣ → ℝ)
  (horder : ∀ x : kˣ, ω (x : k) = ((order x : ℝ) : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard)

/-- The compatible root valuation class from the Chevalley model, transported along
its pinned comparison to the actual torus and group. -/
def chevalleyApartment : KPApartmentData p.inclusion order :=
  (ChevalleyRootFamily.apartmentData M ω order horder hvalues).transport
    (p.chevalleyIso M).torusIso (p.chevalleyIso M).groupIso (p.chevalleyIso_square M)

/-- The unadjusted point at the root valuation of the given split pinning. -/
def chevalleyApartmentOrigin : (p.chevalleyApartment M ω order horder hvalues).Apartment :=
  (ChevalleyRootFamily.apartmentData M ω order horder hvalues).apartmentTransportEquiv
    (p.chevalleyIso M).torusIso (p.chevalleyIso M).groupIso (p.chevalleyIso_square M)
    ⟨ChevalleyRootFamily.family M ω, AddAction.mem_orbit_self _⟩

/-- Each pinned Chevalley coordinate has its field value at the origin,
including infinite value at the identity. -/
theorem chevalleyApartmentOrigin_value (a : p.rootIndex) (x : k) :
    (p.chevalleyApartmentOrigin M ω order horder hvalues).val (p.rootDatum.root a)
      (p.chevalleyRootCoordEquiv M a (Multiplicative.ofAdd x) : rationalPoints G) = ω x := by
  rw [p.chevalleyRootCoordEquiv_apply, ← p.chevalleyIso_root M, chevalleyApartmentOrigin,
    KPApartmentData.apartmentTransportEquiv_value]
  change ChevalleyRootFamily.family M ω (charOf k (p.rootDatum.root a)) (M.rootPt a x) = ω x
  rw [ChevalleyRootFamily.family_root]
  exact additiveRootValue_coordinate ω (ChevalleyRootFamily.rootCoord M a) x

/-- The value formula applies to the actual normalized simple maps from the pinning. -/
theorem chevalleyApartmentOrigin_normalizedRootValue (a : p.base.support)
    (f : p.NormalizedRootParametrization a) (x : k) :
    (p.chevalleyApartmentOrigin M ω order horder hvalues).val (p.rootDatum.root a.val)
      (f.toRootParametrization.rationalPoint x) = ω x := by
  have h := p.chevalleyRootParametrization_eq_normalized M a f
  have hpoint : (p.chevalleyRootParametrization M a.val).rationalPoint x =
      f.toRootParametrization.rationalPoint x := by
    change _ ≫ (p.chevalleyRootParametrization M a.val).hom.hom.hom =
      _ ≫ f.hom.hom.hom
    rw [h]
  rw [← hpoint, p.chevalleyRootParametrization_rationalPoint]
  exact p.chevalleyApartmentOrigin_value M ω order horder hvalues a.val x

end Langlands.GroupScheme.SplitPinning
