import Langlands.Endoscopy.MW.MatrixOuter
import Langlands.Endoscopy.MW.QuasiSplitDual
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting

/-! # The matrix pinning in the transfer factor convention -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Generic Parameter Ngo LocalDuality TransferFactor

/-- For a rational splitting and a closed realization of its complex dual,
individual lifts implementing the pinned action give dual group data with
the prescribed dual torus embedding. -/
def MatrixPinningStatement : Prop :=
  ∀ {F K : Type} [Field F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F K H), IsRationalSplitting d →
    ∀ {W : Type} [Group W] (q : W →* Gal(K/F)) (L : MatrixLGroup W)
      (R : MatrixRepresentation (complexDual (pinningDatum d)) (Fin L.n)),
      IsClosedSubgroup R → R.rationalMatrix.range = L.dual →
      (∀ w, ∃ g, (g, w) ∈ L.group ∧
        Implements R g (dualPinnedAction (pinningDatum d) (pinningStar d (q w)))) →
      ∃ x, IsDualGroupData L.group d q
        (R.rationalMatrix.comp (dualSection (pinningDatum d))) x

end Langlands.Endoscopy.MW
