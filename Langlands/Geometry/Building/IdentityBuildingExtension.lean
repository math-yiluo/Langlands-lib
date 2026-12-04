import Langlands.Geometry.Building.AbsolutelySpecial
import Langlands.Geometry.Building.Kottwitz.UnramifiedZeroPointsMapProof
import Langlands.Geometry.Building.IntegerValuationBuildingIsoTransport
import Langlands.GroupScheme.GeometricComponentCanonicalIdentity
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # The identity member of scalar extension of buildings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The pullback comparison for the identity field extension. -/
def identityScalarChangeIso (G : GroupScheme (Spec (CommRingCat.of k))) :
    G ≅ baseChanged k k G :=
  (selfBaseChangeIso k G).symm

/-- The self-pullback projection takes the extension of a rational point back
to that point. -/
theorem rationalPoints_map_selfBaseChangeIso_rationalExtend (g : rationalPoints G) :
    rationalPoints.map (selfBaseChangeIso k G).hom (rationalExtend k k G g) = g := by
  apply (rationalCoeffEquiv k G).injective
  rw [← baseChangeCoeffEquiv_self, baseChangeCoeffEquiv_rationalExtend]
  change Lie.affineMap G (Algebra.ofId k k) (rationalCoeffEquiv k G g) = rationalCoeffEquiv k G g
  have h : Algebra.ofId k k = AlgHom.id k k := by ext
  rw [h, Lie.affineMap_id]

private theorem rationalPoints_map_inv_map_hom {G G' : GroupScheme (Spec (CommRingCat.of k))}
    (e : G ≅ G') (y : rationalPoints G) :
    rationalPoints.map e.inv (rationalPoints.map e.hom y) = y :=
  (rationalPoints.mapEquiv e).symm_apply_apply y

/-- The inverse self-pullback comparison is extension of rational points. -/
theorem rationalPoints_map_selfBaseChangeIso_inv (g : rationalPoints G) :
    rationalPoints.map (selfBaseChangeIso k G).inv g = rationalExtend k k G g :=
  calc rationalPoints.map (selfBaseChangeIso k G).inv g
      = rationalPoints.map (selfBaseChangeIso k G).inv
          (rationalPoints.map (selfBaseChangeIso k G).hom (rationalExtend k k G g)) := by
        rw [rationalPoints_map_selfBaseChangeIso_rationalExtend]
    _ = rationalExtend k k G g := rationalPoints_map_inv_map_hom _ _

private theorem identityScalarChangeIso_hom :
    (identityScalarChangeIso G).hom = (selfBaseChangeIso k G).inv := rfl

/-- The comparison induces the original scalar-extension homomorphism on points. -/
@[simp]
theorem rationalPoints_map_identityScalarChangeIso (g : rationalPoints G) :
    rationalPoints.map (identityScalarChangeIso G).hom g = rationalExtend k k G g := by
  rw [identityScalarChangeIso_hom, rationalPoints_map_selfBaseChangeIso_inv]

variable [IsAffineHom G.X.hom] {v : Valuation k (WithZero (Multiplicative ℤ))}
  (hv : Function.Surjective v) (B : IntegerValuationBuildingData v G)

private instance : IsAffineHom (baseChanged k k G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k k))
  infer_instance

namespace FiniteSeparableBuildingExtension

/-- The identity scalar extension is the existing building comparison along
`G ≅ G ×ₖ k`, with the original normalized valuation and ramification factor one. -/
def identity : FiniteSeparableBuildingExtension B k where
  valuation := v
  valuation_surjective := hv
  ramificationIndex := 1
  ramificationIndex_pos := Nat.one_pos
  valuation_base a := by rw [Algebra.algebraMap_self_apply, pow_one]
  target := B.mapIso (identityScalarChangeIso G)
  embedding := (B.mapIsoReducedBuildingEquiv (identityScalarChangeIso G)).toEmbedding
  equivariant g y := by
    change B.mapIsoReducedBuildingEquiv (identityScalarChangeIso G) (g • y) =
      rationalExtend k k G g • B.mapIsoReducedBuildingEquiv (identityScalarChangeIso G) y
    rw [B.mapIsoReducedBuildingEquiv_smul, rationalPoints_map_identityScalarChangeIso]

/-- In the identity extension ordinary specialness agrees in both directions. -/
theorem identity_isSpecialPoint_iff (y : B.ReducedBuilding) :
    (identity hv B).target.IsSpecialPoint ((identity hv B).embedding y) ↔ B.IsSpecialPoint y :=
  B.isSpecialPoint_mapIso_iff (identityScalarChangeIso G) y

end FiniteSeparableBuildingExtension

namespace IntegerValuationBuildingData

/-- The identity member of a scalar-extension family detects base specialness. -/
theorem IsAbsolutelySpecial.isSpecialPoint_of_identity {F : FiniteSeparableBuildingExtensions B}
    {x : B.ReducedBuilding} (hx : B.IsAbsolutelySpecial F x)
    (hF : F k = FiniteSeparableBuildingExtension.identity hv B) : B.IsSpecialPoint x := by
  apply (FiniteSeparableBuildingExtension.identity_isSpecialPoint_iff hv B x).mp
  have h := hx k
  rwa [hF] at h

end IntegerValuationBuildingData
end Langlands.Geometry.Building
