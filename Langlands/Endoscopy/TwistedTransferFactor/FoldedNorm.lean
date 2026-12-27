import Langlands.Endoscopy.TwistedTransferFactor.CorootFibre

/-! # Restricted roots and their doubles in the twisted pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus LocalDuality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SplittingFrame

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
  (X : SplittingFrame B θ i a)

/-- Sum of the transported roots over a fibre of restriction, with each
absolute root index occurring once. -/
def rootSum (x : splitCharacters F K (subgroup θ)) : splitCharacters F K T :=
  ∑ j ∈ X.fibre x, transportedRoot d X.e j

end SplittingFrame

/-- Doubling is injective on the restricted roots. A root with a double in
the set has no half there, and the two fibres give equal root and coroot norms. -/
def FoldedNormStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a),
    let R := X.restrictedSet
    Set.InjOn (fun x : splitCharacters F K (subgroup θ) => x + x) ↑R ∧
      ∀ x ∈ R, x + x ∈ R → (¬ ∃ y ∈ R, y + y = x) ∧
        X.rootSum (x + x) = X.rootSum x ∧ X.corootSum (x + x) = X.corootSum x

end Langlands.Endoscopy.TwistedTransferFactor
