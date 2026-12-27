import Langlands.Endoscopy.TwistedTransferFactor.RootFamily

/-! # Independence of the root norms from the splitting frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme FixedTorus LocalDuality TransferFactor SplittingFrame

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Pullback of a family on restricted roots to the absolute roots. -/
def SplittingFrame.PullsBack {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a) (b : splitCharacters F K T → Kˣ)
    (A : splitCharacters F K (subgroup θ) → Kˣ) : Prop :=
  ∀ j, b (transportedRoot d X.e j) = A (X.restriction j)

/-- The restricted set, norm characters and cocharacters, their values and
pullback of auxiliary data are intrinsic to the twisted torus inclusion. -/
def FrameNormStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d d' : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {B' : TwistedPinning d' α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a a' : splitCharacters F K T → Kˣ},
    IsConnectedReductive G → ∀ (X : SplittingFrame B θ i a) (Y : SplittingFrame B' θ i a'),
    X.restrictedSet = Y.restrictedSet ∧ X.rootSum = Y.rootSum ∧ X.corootSum = Y.corootSum ∧
    (∀ t s, X.rootValues t s = Y.rootValues t s) ∧
    ∀ b A, X.PullsBack b A ↔ Y.PullsBack b A

end Langlands.Endoscopy.TwistedTransferFactor
