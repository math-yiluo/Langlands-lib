import Langlands.Endoscopy.TwistedTransferFactor.SplittingComposition
import Langlands.Endoscopy.TwistedTransferFactor.SplittingDecomposition

/-! # The splitting invariant in the fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SplittingFrame

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
  (X : SplittingFrame B θ i a)

/-- The cocycle has the prescribed diagonal path values. -/
def IsDiagonal (z : Cycle K T) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (P : SplittingPath X X σ), z.val σ = P.value

/-- The class is represented in `S` by a lift of the diagonal cocycle. -/
def IsRefinement (j : S ⟶ T) (c : TorusH1 F K S) : Prop :=
  ∃ (z : Cycle K T) (w : Cycle K S) (hw : IsLocallyConstant w.val),
    X.IsDiagonal z ∧ Lifts j z w ∧ lcClass w hw = c

end SplittingFrame

/-- The diagonal formula defines a fixed splitting cocycle. Changes of frame are
fixed coboundaries. For a model of the fixed torus the refined splitting class is
unique, independent of the frame, and maps to an ordinary splitting invariant. -/
def RefinedSplittingStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ},
    B.GaloisEquivariant → ∀ X : SplittingFrame B θ i a,
    (∃! z, X.IsDiagonal z) ∧
    (∀ z, X.IsDiagonal z → IsLocallyConstant z.val ∧ IsSplittingCocycle d i a z ∧
      (∀ σ, onPoints K θ.hom (z.val σ) = z.val σ) ∧
      ∀ (Y : SplittingFrame B θ i a) z', Y.IsDiagonal z' → FixedBoundary θ z z') ∧
    ∀ {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S ⟶ T}, Model K θ j →
      (∃! c, X.IsRefinement j c) ∧ ∀ c, X.IsRefinement j c →
        IsSplittingInvariant d i a (torusH1Map F K j c) ∧
        ∀ Y : SplittingFrame B θ i a, Y.IsRefinement j c

end Langlands.Endoscopy.TwistedTransferFactor
