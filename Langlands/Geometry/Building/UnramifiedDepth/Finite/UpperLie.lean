import Langlands.Geometry.Building.UnramifiedDepth.Finite.LieTower
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # Lie maps into a common upper field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Geometry.Building

open GroupScheme GaloisPointComparison

section Postcomposition

variable {K A : Type u} [Field K] [AddMonoid A]
  {J H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
  (S : Type u) [CommRing S] [Algebra S K]
  (f : J ⟶ H) (e : A →+ GenericLie S J)

private def mapAfter : A →+ GenericLie S H :=
  (GenericLie.map S f).toAddMonoidHom.comp e

private theorem mapAfter_apply (X : A) : mapAfter S f e X = GenericLie.map S f (e X) := rfl

end Postcomposition

section ExtendAlong

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  (R S : Type u) [CommRing S] [Algebra S K]
  (f : baseChanged k K G ⟶ H)

private def extendAlong : GenericLie R G →+ GenericLie S H :=
  mapAfter S f (GenericLie.baseChangeMap R S K G)

private theorem extendAlong_apply (X : GenericLie R G) :
    extendAlong R S f X = GenericLie.map S f (GenericLie.baseChangeMap R S K G X) :=
  mapAfter_apply S f (GenericLie.baseChangeMap R S K G) X

end ExtendAlong

section Relative

variable (k l K : Type u) [Field k] [Field l] [Field K]
  [Algebra k l] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
  (R S : Type u) [CommRing S] [Algebra S K]

/-- Extend a Lie vector from the intermediate field into the direct upper base change. -/
def relativeLieExtend : GenericLie R (baseChanged k l G) →+ GenericLie S (baseChanged k K G) :=
  extendAlong R S (towerBaseChangeIso k l K G).hom

/-- On a vector, relative extension is scalar extension followed by the differential
of the pullback comparison. -/
theorem relativeLieExtend_apply (X : GenericLie R (baseChanged k l G)) :
    relativeLieExtend k l K G R S X =
      GenericLie.map S (towerBaseChangeIso k l K G).hom
        (GenericLie.baseChangeMap R S K (baseChanged k l G) X) :=
  extendAlong_apply R S (towerBaseChangeIso k l K G).hom X

variable [CommRing R] [Algebra R l]
  (R₀ : Type u) [CommRing R₀] [Algebra R₀ k]

/-- Extending a Lie vector through the intermediate field gives its direct extension. -/
theorem relativeLieExtend_baseChangeMap (X : GenericLie R₀ G) :
    relativeLieExtend k l K G R S (GenericLie.baseChangeMap R₀ R l G X) =
      GenericLie.baseChangeMap R₀ S K G X := by
  rw [relativeLieExtend_apply]
  exact GenericLie.baseChangeMap_tower G R₀ R S X

end Relative

section Upper

variable (l L K : Type u) [Field l] [Field L] [Field K] [Algebra l L] [Algebra l K]
  [Algebra L K] [IsScalarTower l L K]
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
  (f : baseChanged l K H ⟶ M) (R S : Type u) [CommRing S] [Algebra S K]

/-- Extend a Lie vector from the upper field `L` and then apply the differential of `f`.
For `f` the tower comparison over the original base field, this is the Lie map
corresponding to `upperGroupPointMap`. -/
def upperLieMap : GenericLie R (baseChanged l L H) →+ GenericLie S M :=
  mapAfter S f (relativeLieExtend l L K H R S)

/-- The upper differential factors through relative extension along `l → L → K`. -/
theorem upperLieMap_apply (X : GenericLie R (baseChanged l L H)) :
    upperLieMap l L K f R S X = GenericLie.map S f (relativeLieExtend l L K H R S X) :=
  mapAfter_apply S f (relativeLieExtend l L K H R S) X

/-- The upper differential is coefficient extension followed by the differential
of the composite comparison morphism. -/
theorem upperLieMap_apply_composite (X : GenericLie R (baseChanged l L H)) :
    upperLieMap l L K f R S X =
      GenericLie.map S ((towerBaseChangeIso l L K H).hom ≫ f)
        (GenericLie.baseChangeMap R S K (baseChanged l L H) X) := by
  rw [upperLieMap_apply, relativeLieExtend_apply, GenericLie.map_comp]

variable [CommRing R] [Algebra R L]
  (R₀ : Type u) [CommRing R₀] [Algebra R₀ l]

/-- The upper Lie comparison commutes with extension from the intermediate field. -/
theorem upperLieMap_baseChangeMap (X : GenericLie R₀ H) :
    upperLieMap l L K f R S (GenericLie.baseChangeMap R₀ R L H X) =
      GenericLie.map S f (GenericLie.baseChangeMap R₀ S K H X) := by
  rw [upperLieMap_apply, relativeLieExtend_baseChangeMap]

end Upper

end Langlands.Geometry.Building
