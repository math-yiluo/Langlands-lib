import Langlands.Endoscopy.MW.DualTwist
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The based twist at a rational pinned origin and its dual -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme Endoscopy Endoscopy.MW Endoscopy.LocalDuality
open Endoscopy.SimultaneousTransfer Multiplicative Ngo

attribute [local instance] Endoscopy.MW.geometricAffine

/-- Identify the twist at the original origin by means of an actual pinned
arrow at the marked rational point, including the actions on both sets of
root indices and the evaluation convention on the dual torus. -/
def Aligned {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G)
    (a : rationalPoints G) (b : d.toSplitPinning.Iso d.toSplitPinning) : Prop :=
  let P := splitPinning (dualDatum (pinningDatum d)) ℂ
  pinnedTwist d (adjointAt θ a) = pinnedTwist d θ ∧
  d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d θ) = b ∧
  (pinnedTwist d θ).val.indexEquiv = b.indexEquiv ∧
  (∀ ν, (pinnedTwist d θ).val.coweightEquiv.symm ν = cocharacterLattice.congr b.torusIso ν) ∧
  (∀ τ, (pinningStar d τ).val = d.galoisAction τ) ∧
  dualSchemeTwist d (adjointAt θ a) = dualSchemeTwist d θ ∧
  IsOfFinOrder (dualSchemeTwist d θ) ∧
  (∃ u : P.Iso P, u.groupIso = (dualSchemeTwist d θ).asIso ∧ u.indexEquiv = b.indexEquiv.symm) ∧
  ∀ κ : DualTorus (pinningDatum d), ∃ κ' : DualTorus (pinningDatum d),
    dualPointTwist d θ (dualSection (pinningDatum d) κ) = dualSection (pinningDatum d) κ' ∧
    ∀ ν, κ' (ofAdd ν) = κ (ofAdd (cocharacterLattice.congr b.torusIso ν))

/-- Rational splitting, finite outer order and the pinned lift at the changed
origin suffice for the contravariant comparison. -/
def OriginStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G)
    (a : rationalPoints G) (b : d.toSplitPinning.Iso d.toSplitPinning),
    TransferFactor.IsRationalSplitting d → FiniteGeometricOuterOrder θ →
    b.groupIso = (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).mapIso
      (adjointAt θ a) → Aligned d θ a b

end Langlands.Stabilization.Descent.ParticularDual
