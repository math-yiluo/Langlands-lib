import Langlands.Endoscopy.MW.DualComparison
import Langlands.Endoscopy.MW.DualTwist
import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # Root datum automorphisms on the complex dual torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality

/-- Dual torus action by the contravariant coweight map. This also applies
to Weyl elements, which need not preserve the chosen base. -/
def dualTorusAut (D : BasedDatum.{0,0,0}) (a : D.datum.Aut) :
    Tk (X := D.Y) ℂ ≅ Tk (X := D.Y) ℂ :=
  torusAut ℂ a.coweightEquiv.toAddEquiv

/-- Effect on characters, cocharacters and points, compatibility with the
pinned action on the entire dual group, and the inverse convention for
the twist attached to a rational chart. -/
def DualTorusActionStatement : Prop :=
  (∀ (D : BasedDatum.{0,0,0}) (a : D.datum.Aut),
    (∀ y, (dualTorusAut D a).hom ≫ charOf ℂ y = charOf ℂ (a.coweightEquiv y)) ∧
    (∀ x, cocharEquiv ℂ D.datum.flip x ≫ (dualTorusAut D a).hom =
      cocharEquiv ℂ D.datum.flip (a.weightEquiv x)) ∧
    ∀ t, dualTorusSections D t ≫ (CommGroupScheme.groupHom (dualTorusAut D a).hom).hom.hom =
      dualTorusSections D (dualAction D a t)) ∧
  (∀ (D : BasedDatum.{0,0,0}) (a : basedAutomorphisms D.datum D.base),
    dualTorusInclusion D ≫ (dualPinnedAction D a).asIso.hom =
      CommGroupScheme.groupHom (dualTorusAut D a.val).hom ≫ dualTorusInclusion D) ∧
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G),
    let a := d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d θ)
    let b := (pinnedTwist d θ)⁻¹
    (∀ χ : characterLattice d.toSplitPinning.torus, b.val.weightEquiv χ = a.torusIso.hom ≫ χ) ∧
    ∀ t, dualAction (pinningDatum d) b.val t = TwistedTransferFactor.pullDual a.torusIso.hom t

end Langlands.Endoscopy.MW
