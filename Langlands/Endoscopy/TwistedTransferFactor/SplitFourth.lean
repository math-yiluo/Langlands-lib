import Langlands.Endoscopy.TwistedTransferFactor.Fourth
import Langlands.Endoscopy.TwistedTransferFactor.SplitDiscriminant

/-! # The fourth factor at a split exchange -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer
universe u

set_option maxHeartbeats 1200000 in
/-- For a matched regular point the moving torus determinant is exactly
    the scalar removed in passing to the ordinary norm. -/
def SplitFourthStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H K J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    [IsAffineHom (G ⊗ H).X.hom] [LocallyOfFiniteType (G ⊗ H).X.hom]
    [IsAffineHom K.X.hom] [LocallyOfFiniteType K.X.hom]
    (τ : H ≅ G) {θ : K ≅ K} {φ : J ≅ J} (N : NormData (Exchange.twist τ) θ)
    (E : Auxiliary θ φ) (δ : Regular φ) (p : Regular (Exchange.twist τ)),
    N.Related (E.project δ.val) p.val →
    let q := Exchange.norm τ p.val
    let b := adjointDifferential (Iso.refl G) q
    let r := Module.finrank F (LinearMap.ker (LinearMap.id - b))
    N.det = 2 ^ r ∧ ksDet N p.val = movingDet b ∧
    ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
      ksFourth N E δ p = sqrtDiscriminant (Iso.refl G) q / sqrtDiscriminant θ (E.project δ.val) ∧
      ∀ y : Regular (Iso.refl G), y.val = q →
        ksFourth N E δ p = Transfer.deltaIV (Iso.refl G) E δ y

end Langlands.Endoscopy.TwistedTransferFactor
