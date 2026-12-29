import Langlands.Endoscopy.MW.DualComparison
import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # Duality of the torus inclusion and the norm map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality

namespace DualNorm
variable (D E : BasedDatum.{0,0,0})

/-- The complex torus with character lattice the coweights of `D`. -/
abbrev torus := Tk (X := D.Y) ℂ

/-- Push cocharacters along a morphism of dual tori, using the original
weight lattices as coordinates. -/
def push (j : torus E ⟶ torus D) : E.X →+ D.X :=
  (cocharEquiv ℂ D.datum.flip).symm.toAddMonoidHom.comp
    ((Preadditive.rightComp (Gm (Spec (CommRingCat.of ℂ))) j).comp
      (cocharEquiv ℂ E.datum.flip).toAddMonoidHom)

/-- Pull characters back along a morphism of dual tori, using the original
coweight lattices as coordinates. -/
def pull (j : torus E ⟶ torus D) : D.Y →+ E.Y :=
  (charEquiv ℂ (X := E.Y)).symm.toAddMonoidHom.comp
    ((Preadditive.leftComp (Gm (Spec (CommRingCat.of ℂ))) j).comp
      (charEquiv ℂ (X := D.Y)).toAddMonoidHom)

end DualNorm
open DualNorm

/-- Transposition for a morphism of complex dual tori and agreement with
the dual map on points used for the twisted transfer factor. -/
def DualNormStatement : Prop :=
  (∀ (D E : BasedDatum.{0,0,0}) (j : torus E ⟶ torus D),
    (∀ x, cocharEquiv ℂ D.datum.flip (push D E j x) = cocharEquiv ℂ E.datum.flip x ≫ j) ∧
    (Mono j → Function.Injective (push D E j)) ∧
    (∀ y, charOf ℂ (pull D E j y) = j ≫ charOf ℂ y) ∧
    (∀ x y, D.datum.toLinearMap (push D E j x) y = E.datum.toLinearMap x (pull D E j y)) ∧
    ∀ t, dualTorusSections E t ≫ (CommGroupScheme.groupHom j).hom.hom =
      dualTorusSections D (t.comp (pull D E j).toMultiplicative)) ∧
  ∀ {F k : Type} [Field F] [Field k] [Algebra F k]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (d : GaloisPinningData F k G) (d' : GaloisPinningData F k H)
    (j : torus (pinningDatum d') ⟶ torus (pinningDatum d))
    (ξ : d.toSplitPinning.torus ⟶ d'.toSplitPinning.torus),
    (∀ χ, ξ ≫ χ = push (pinningDatum d) (pinningDatum d') j χ) →
    (∀ y : cocharacterLattice d.toSplitPinning.torus,
      pull (pinningDatum d) (pinningDatum d') j y = y ≫ ξ) ∧
    ∀ t, dualTorusSections (pinningDatum d') t ≫ (CommGroupScheme.groupHom j).hom.hom =
      dualTorusSections (pinningDatum d) (TwistedTransferFactor.pullDual ξ t)

end Langlands.Endoscopy.MW
