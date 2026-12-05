import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension
import Langlands.Geometry.Building.IntegerValuationBuildingComparison

/-! # Independence of the scalar extension of a quasi-split building from the choices -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- KP §7.9.2: the scalar extension `quasiSplitFiniteSeparableExtension` of the building of a
quasi-split group to a finite separable extension `ℓ/k` does not depend on the choices. Take two
finite Galois extensions `K₁`, `K₂` of `k` containing `ℓ`, Galois-compatible pinnings `P₁`, `P₂`
over them whose tori represent the centralizer of the maximal split torus `B.S`, and two
building data `C₁`, `C₂` for `G ×ₖ ℓ` with the normalized prolonged valuation, each on the
largest split subtorus of the base change of the corresponding torus. If `C₁` and `C₂` have the
same maximal split torus, through `e`, the two maps into their reduced buildings agree after the
comparison `buildingComparison` of `C₁` with `C₂`. -/
def QuasiSplitScalarExtensionIndependenceStatement : Prop :=
  ∀ (k ℓ : Type u) [Field k] [Field ℓ] [Algebra k ℓ] [FiniteDimensional k ℓ]
    [Algebra.IsSeparable k ℓ]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (K₁ : Type u) [Field K₁] [Algebra k K₁] [Algebra ℓ K₁] [IsScalarTower k ℓ K₁]
    [FiniteDimensional k K₁] [IsGalois k K₁] [FiniteDimensional ℓ K₁] [IsGalois ℓ K₁]
    (P₁ : GaloisCompatiblePinningData k K₁ G)
    (hj₁ : (torusCentralizer B.i).IsRepresentedBy P₁.inclusion)
    (hjc₁ : IsClosedSubgroup P₁.inclusion)
    (K₂ : Type u) [Field K₂] [Algebra k K₂] [Algebra ℓ K₂] [IsScalarTower k ℓ K₂]
    [FiniteDimensional k K₂] [IsGalois k K₂] [FiniteDimensional ℓ K₂] [IsGalois ℓ K₂]
    (P₂ : GaloisCompatiblePinningData k K₂ G)
    (hj₂ : (torusCentralizer B.i).IsRepresentedBy P₂.inclusion)
    (hjc₂ : IsClosedSubgroup P₂.inclusion)
    (C₁ C₂ : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ)
      (baseChanged k ℓ G))
    (a₁ : C₁.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P₁.torus).toGrp)
    (ha₁ : IsLargestSplitSubtorus a₁)
    (hCa₁ : a₁ ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P₁.inclusion = C₁.i)
    (a₂ : C₂.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P₂.torus).toGrp)
    (ha₂ : IsLargestSplitSubtorus a₂)
    (hCa₂ : a₂ ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P₂.inclusion = C₂.i)
    (e : C₁.S ≅ C₂.S)
    (h : C₁.i ≫ (Iso.refl (baseChanged k ℓ G)).hom = CommGroupScheme.groupHom e.hom ≫ C₂.i)
    (x : B.ReducedBuilding),
    C₁.buildingComparison C₂ e (Iso.refl _) h
        ((quasiSplitFiniteSeparableExtension hv hH P₁ B hj₁ hjc₁ C₁ a₁ ha₁ hCa₁).embedding x) =
      (quasiSplitFiniteSeparableExtension hv hH P₂ B hj₂ hjc₂ C₂ a₂ ha₂ hCa₂).embedding x

end Langlands.Geometry.Building
