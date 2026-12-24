import Langlands.Endoscopy.TwistedTransferFactor.SplittingPath

/-! # The twisted splitting formula in pinned coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A path gives the corrected Tits section in the pinned torus, depends only on
its translated endpoint for fixed frames, and recovers the usual inversion product
when both frames agree. -/
def SplittingFormulaStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [Infinite K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    {X Y : SplittingFrame B θ i a} {σ : K ≃ₐ[F] K} (P : SplittingPath X Y σ),
    (∀ j, characterLattice.galoisRepresentation F K T σ (transportedRoot d Y.e j) =
      transportedRoot d X.e (P.w.val.indexEquiv ((d.galoisAction σ).indexEquiv j))) ∧
    affinePointsTarget T.toGrp i (CommAlgCat.of F K) P.value =
      X.h * basePoints F K G (Splitting.corrected d.toSplitPinning B.n
        (fun j => a (transportedRoot d X.e j)) P.w) * (σ • Y.h)⁻¹ ∧
    (∀ {τ : K ≃ₐ[F] K} (Q : SplittingPath X Y τ), σ • Y.h = τ • Y.h →
      P.w = Q.w ∧ P.value = Q.value) ∧
    ∀ Q : SplittingPath X X σ, Q.x = splittingTorusPart d a X.e σ

end Langlands.Endoscopy.TwistedTransferFactor
