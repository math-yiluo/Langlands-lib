import Langlands.Endoscopy.TwistedTransferFactor.RestrictedGauge

/-! # Fibres of restriction and twisted a-data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Restriction identifies the twist orbits with the restricted roots.
A function gives invariant absolute `a`-data precisely when its root values
are the pullback of `a`-data on the full restricted set. -/
def RestrictionFibresStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a),
    (∀ j k, X.restriction j = X.restriction k ↔ ∃ n : ℕ, (X.roots.perm ^ n) j = k) ∧
    (IsConnectedReductive G →
      (∀ x, x ∈ rootFinset K i ↔ ∃ j, transportedRoot d X.e j = x) ∧
      ∀ b : splitCharacters F K T → Kˣ,
      IsADatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) b ∧
          X.roots.Invariant b ↔
        ∃ A : splitCharacters F K (subgroup θ) → Kˣ,
          IsADatum (characterLattice.galoisRepresentation F K (subgroup θ)) X.restrictedSet A ∧
          ∀ j, b (transportedRoot d X.e j) = A (X.restriction j))

end Langlands.Endoscopy.TwistedTransferFactor
