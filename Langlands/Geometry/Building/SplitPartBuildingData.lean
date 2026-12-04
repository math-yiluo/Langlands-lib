import Langlands.Geometry.Building.HenselianExtensionValuation
import Langlands.Geometry.Building.QuasiSplitIntegerApartmentExistenceProof
import Langlands.GroupScheme.Rational.LargestSplitBaseChange
import Langlands.GroupScheme.Rational.InnerFormTrivialityBaseChange

/-! # Building data over a finite separable extension on the split part of a centralizer
torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)

/-- Building data for `G ×ₖ ℓ` over the integer-normalized valuation of `ℓ`, whose maximal
split torus is a largest split subtorus of the base change of `T`. -/
structure SplitPartBuildingData (ℓ : Type u) [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ]
    [Algebra.IsSeparable k ℓ] where
  /-- The building data over `ℓ`. -/
  building : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G)
  /-- The maximal split torus as a subtorus of the base change of `T`. -/
  splitPart : building.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T).toGrp
  /-- It is a largest split subtorus of the base change of `T`. -/
  isLargest : IsLargestSplitSubtorus splitPart
  /-- Followed by the base change of `j` it is the inclusion of the building data. -/
  comp_eq : splitPart ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map j = building.i

private instance splitPartAffine : IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance splitPartFiniteType : LocallyOfFiniteType (baseChanged k ℓ G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

/-- If `G` is quasi-split and `j` is a closed subgroup representing the centralizer of a split
torus factoring through it, then such building data exist over every finite separable
extension. -/
theorem nonempty_splitPartBuildingData (hG : IsQuasiSplit G)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsSplitTorus S.toGrp)
    (s : S.toGrp ⟶ T.toGrp) (hjc : IsClosedSubgroup j)
    (hrep : (torusCentralizer (s ≫ j)).IsRepresentedBy j) :
    Nonempty (SplitPartBuildingData hv hH j ℓ) := by
  have : IsAffine (baseChanged k ℓ G).X.left := isAffine_of_isAffineHom (baseChanged k ℓ G).X.hom
  obtain ⟨A, a, ha⟩ := exists_largestSplitSubtorus_of_isClosedSubgroup (baseChanged k ℓ G)
    ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map j) (hjc.baseChange (algebraBaseMap k ℓ))
  have hmax : IsMaximalSplitTorus (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map j) :=
    ha.isMaximalSplitTorus_baseChange hS s j hjc hrep
  let := mono_of_isMaximalSplitTorus hmax
  obtain ⟨D, Z, hDZ⟩ := quasiSplitIntegerApartmentExistence ℓ (henselianExtensionValuation hv hH ℓ)
    (henselianExtensionValuation_surjective hv hH ℓ) (henselianExtensionValuation_henselian hv hH ℓ)
    (baseChanged k ℓ G) hG.fieldExtension A
    (a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map j) hmax
  let C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G) :=
    { isConnectedReductive := hG.fieldExtension.isConnectedReductive
      S := A
      i := a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map j
      isMaximalSplitTorus := hmax
      apartment := D
      centralizer := Z
      isOmegaCompatible := hDZ }
  exact ⟨⟨C, a, ha, rfl⟩⟩

end Langlands.Geometry.Building
