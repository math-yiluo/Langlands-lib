import Langlands.Endoscopy.TwistedTransferFactor.SplitExchange
import Langlands.Endoscopy.Transfer.Matching

/-! # Full discriminant of a split exchange -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u

set_option maxHeartbeats 1200000 in
/-- The full Lie quotient retains one eigenvalue two per fixed dimension of
    the norm. The same scalar after normalization multiplies the ordinary ΔIV. -/
def SplitDiscriminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    [IsAffineHom (G ⊗ H).X.hom] [LocallyOfFiniteType (G ⊗ H).X.hom]
    (τ : H ≅ G) (p : rationalPoints (G ⊗ H)),
    let a := adjointDifferential (Exchange.twist τ) p
    let b := adjointDifferential (Iso.refl G) (Exchange.norm τ p)
    let r := Module.finrank F (LinearMap.ker (LinearMap.id - b))
    Module.finrank F (LinearMap.ker (LinearMap.id - a)) = r ∧
    movingDet a = 2 ^ r * movingDet b ∧
    ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
      let c : ℂ := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (2 : F) ^ r)
      sqrtDiscriminant (Exchange.twist τ) p = c * sqrtDiscriminant (Iso.refl G) (Exchange.norm τ p) ∧
      ∀ {K J : GroupScheme (Spec (CommRingCat.of F))}
        [IsAffineHom K.X.hom] [LocallyOfFiniteType K.X.hom]
        {θ : K ≅ K} {φ : J ≅ J} (E : Auxiliary θ φ) (δ : Regular φ)
        (x : Regular (Exchange.twist τ)) (y : Regular (Iso.refl G)),
        x.val = p → y.val = Exchange.norm τ p →
          Transfer.deltaIV (Exchange.twist τ) E δ x = c * Transfer.deltaIV (Iso.refl G) E δ y

end Langlands.Endoscopy.TwistedTransferFactor
