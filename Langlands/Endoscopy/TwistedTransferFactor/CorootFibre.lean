import Langlands.Endoscopy.TwistedTransferFactor.RestrictionFibres

/-! # The coroot norm of a restricted root -/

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

local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Absolute root indices restricting to the specified character. -/
def fibre (x : splitCharacters F K (subgroup θ)) : Finset d.rootIndex :=
  (Set.toFinite {j | X.restriction j = x}).toFinset

/-- Sum of the transported coroots in the fibre, with each index used once. -/
def corootSum (x : splitCharacters F K (subgroup θ)) : cocharacterLattice ((bc).obj T) :=
  ∑ j ∈ X.fibre x, d.toSplitPinning.rootDatum.coroot j ≫ X.e.hom

/-- The coroot norm as a cocharacter of the fixed subgroup, extended by zero
away from the restricted roots. -/
def IsCorootNorm (y : splitCharacters F K (subgroup θ) →
    cocharacterLattice ((bc).obj (subgroup θ))) : Prop :=
  ∀ x, y x ≫ (bc).map (FixedTorus.inclusion θ) = X.corootSum x

end SplittingFrame

/-- Coroot norms lift uniquely, are odd and equivariant and take only the
values `1` and `-1` on fixed dual points at symmetric roots. -/
def CorootFibreStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a),
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    let τ := torusAction F K (subgroup θ)
    (∃! y, X.IsCorootNorm y) ∧ ∀ y, X.IsCorootNorm y →
      (∀ x, y (-x) = -y x) ∧ (∀ σ x, y (ρ σ x) = τ σ (y x)) ∧
      ∀ (κ : fixedDual τ) x, IsSymmetric ρ x →
        κ.val (.ofAdd (y x)) = 1 ∨ κ.val (.ofAdd (y x)) = -1

end Langlands.Endoscopy.TwistedTransferFactor
