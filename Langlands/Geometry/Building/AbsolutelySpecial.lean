import Langlands.Geometry.Building.Admissible.IntegerEnlarged
import Langlands.GroupScheme.GaloisPointRational

/-! # Absolute specialness for finite separable scalar extension of buildings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)

section Extension

variable (ℓ : Type u) [Field ℓ] [Algebra k ℓ]

private instance : IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

/-- The normalized target building data and the equivariant embedding for a scalar
extension. The valuation comparison on base scalars uses the ramification index. -/
structure FiniteSeparableBuildingExtension where
  valuation : Valuation ℓ (WithZero (Multiplicative ℤ))
  valuation_surjective : Function.Surjective valuation
  ramificationIndex : ℕ
  ramificationIndex_pos : 0 < ramificationIndex
  valuation_base : ∀ a : k, valuation (algebraMap k ℓ a) = v a ^ ramificationIndex
  target : IntegerValuationBuildingData valuation (baseChanged k ℓ G)
  embedding : B.ReducedBuilding ↪ target.ReducedBuilding
  equivariant : ∀ (g : rationalPoints G) (x : B.ReducedBuilding),
    embedding (g • x) = rationalExtend k ℓ G g • embedding x

end Extension

/-- A choice of the extension building and map for each finite separable field extension. -/
abbrev FiniteSeparableBuildingExtensions :=
  ∀ (ℓ : Type u) [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ],
    FiniteSeparableBuildingExtension B ℓ

namespace IntegerValuationBuildingData

variable {B} (E : FiniteSeparableBuildingExtensions B)

/-- KP Definition 7.11.1(2). The reduced point is special after each finite separable
extension, with the identity extension included in the quantifier. -/
def IsAbsolutelySpecial (x : B.ReducedBuilding) : Prop :=
  ∀ (ℓ : Type u) [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ],
    (E ℓ).target.IsSpecialPoint ((E ℓ).embedding x)

/-- On the enlarged building apply absolute specialness to the reduced projection. -/
def IsAbsolutelySpecialEnlarged (x : B.EnlargedBuilding) : Prop :=
  IsAbsolutelySpecial E x.1

/-- Specialness in any specified finite separable extension follows by evaluation of the
absolute predicate at that extension. -/
theorem IsAbsolutelySpecial.isSpecialPoint_extension {x : B.ReducedBuilding}
    (hx : IsAbsolutelySpecial E x) (ℓ : Type u) [Field ℓ] [Algebra k ℓ]
    [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] :
    (E ℓ).target.IsSpecialPoint ((E ℓ).embedding x) := hx ℓ

/-- At the identity, the comparison with the original building gives original specialness. -/
theorem IsAbsolutelySpecial.isSpecialPoint {x : B.ReducedBuilding} (hx : IsAbsolutelySpecial E x)
    (hidentity : (E k).target.IsSpecialPoint ((E k).embedding x) → B.IsSpecialPoint x) :
    B.IsSpecialPoint x :=
  hidentity (hx k)

/-- Equivariance of scalar extension and invariance of ordinary specialness give invariance
of absolute specialness under the original group of rational points. -/
theorem IsAbsolutelySpecial.smul {x : B.ReducedBuilding} (hx : IsAbsolutelySpecial E x)
    (g : rationalPoints G) : IsAbsolutelySpecial E (g • x) := by
  intro ℓ _ _ _ _
  rw [(E ℓ).equivariant]
  exact KPApartmentData.IsSpecialBuildingPoint.smul (E ℓ).target.apartment
    (hx ℓ) (rationalExtend k ℓ G g)

end IntegerValuationBuildingData

end Langlands.Geometry.Building
