import Langlands.Endoscopy.TwistedTransferFactor.RootFamily

/-! # Separation of positive multiples of norms of indivisible roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false

/-- Positive multiples of the orbit sums indexed by indivisible restricted roots
are nonzero and determine both the restricted root and the multiplier. -/
def ScaledNormStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a),
    let R := indivisible X.restrictedSet
    ∀ x ∈ R, ∀ p : ℤ, 0 < p → p • X.rootSum x ≠ 0 ∧
      ∀ y ∈ R, ∀ q : ℤ, 0 < q →
        (p • X.rootSum x = q • X.rootSum y ↔ x = y ∧ p = q)

end Langlands.Endoscopy.TwistedTransferFactor
