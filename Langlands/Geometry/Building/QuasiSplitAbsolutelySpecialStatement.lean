import Langlands.Geometry.Building.QuasiSplitScalarExtensionFamily
import Langlands.Geometry.Building.QuasiSplitChevalleyPoints
import Langlands.Geometry.Building.AbsolutelySpecial

/-! # Absolutely special points on the apartment of a quasi-split group -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- KP Proposition 7.11.4, conditions (1), (2) and (4), with existence. Let `G` be
quasi-split over a field with a surjective integer valuation and Henselian valuation ring,
and let the scalar extensions of its building to the finite separable extensions be
`quasiSplitScalarExtensions`. For the unadjusted Chevalley point `o` of a Galois-compatible
pinning whose torus represents the centralizer of the maximal split torus, and a real
cocharacter `w`, the point `x = o + w` of the apartment is absolutely special exactly when
`a(w)` lies in `v_a ℤ` for every nondivisible relative root `a`, and exactly when `x` is a
Chevalley point. Absolutely special points exist. -/
def QuasiSplitAbsolutelySpecialStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (hG : IsQuasiSplit G)
    (B : IntegerValuationBuildingData v G) (Z : TorusCentralizerTorusData B.i),
    (∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
      (P : GaloisCompatiblePinningData k K G)
      (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
      (hjc : IsClosedSubgroup P.inclusion) (w : V B.S),
      let x := (rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc
      (IntegerValuationBuildingData.IsAbsolutelySpecial (quasiSplitScalarExtensions hv hH Z hG)
          (B.apartmentMap x) ↔ B.IsRootFieldLatticeTranslation hv hH P hj w) ∧
        (IntegerValuationBuildingData.IsAbsolutelySpecial (quasiSplitScalarExtensions hv hH Z hG)
          (B.apartmentMap x) ↔ B.IsChevalleyPoint hv hH x)) ∧
    ∃ x : B.ReducedBuilding,
      IntegerValuationBuildingData.IsAbsolutelySpecial (quasiSplitScalarExtensions hv hH Z hG) x

end Langlands.Geometry.Building
