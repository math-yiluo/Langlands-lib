import Langlands.Endoscopy.TwistedTransferFactor.SplittingAction
import Langlands.Endoscopy.TwistedTransferFactor.FixedKernel
import Langlands.GroupScheme.SimplyConnected.Basic

/-! # Connectedness of the fixed torus for a stable positive system -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme FixedTorus

universe u

/-- A twist preserving a positive system on a maximal torus in a simply connected
semisimple group gives a permutation basis and the canonical fixed torus model. -/
def PinnedFixedStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {θ : T ≅ T}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (b : SplittingAction d θ e), IsSimplyConnected G →
      (∀ i, b.perm i ∈ d.toSplitPinning.base.support ↔ i ∈ d.toSplitPinning.base.support) ∧
      Permuted K θ ∧ Model K θ (FixedTorus.inclusion θ)

end Langlands.Endoscopy.TwistedTransferFactor
