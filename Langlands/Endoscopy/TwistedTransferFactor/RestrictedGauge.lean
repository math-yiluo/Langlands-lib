import Langlands.Endoscopy.TwistedTransferFactor.SplittingPath
import Langlands.Endoscopy.TwistedTransferFactor.FixedKernel
import Langlands.Endoscopy.TransferFactor.ADataChangeLattice

/-! # The positive system on the full set of restricted roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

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

/-- Restrict the transported absolute root to the full fixed subgroup. -/
def restriction (j : d.rootIndex) : splitCharacters F K (subgroup θ) :=
  (CommGroupScheme.baseChange (algebraBaseMap F K)).map (FixedTorus.inclusion θ) ≫
    transportedRoot d X.e j

/-- Includes divisible roots and forgets multiplicities. -/
def restrictedSet : Finset (splitCharacters F K (subgroup θ)) :=
  (Set.finite_range X.restriction).toFinset

/-- The gauge is induced from the pinned positive system. -/
def IsGauge (g : ADataChange.Gauge (characterLattice.galoisRepresentation F K (subgroup θ))
    X.restrictedSet) : Prop := ∀ j, g.pos (X.restriction j) ↔ d.toSplitPinning.base.IsPos j

end SplittingFrame

/-- Cocharacters of the fixed subgroup and descent of positivity and Galois stability
of the restricted roots. The cocharacter giving the signs has twice the absolute height. -/
def RestrictedGaugeStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a),
    let bc := CommGroupScheme.baseChange (algebraBaseMap F K)
    let S := bc.obj (subgroup θ)
    (∀ x : cocharacterLattice (bc.obj T), x ≫ bc.map θ.hom = x ↔
      ∃! y : cocharacterLattice S, y ≫ bc.map (FixedTorus.inclusion θ) = x) ∧
    (∃ y : cocharacterLattice S, ∀ j, latticePairing S (X.restriction j) y =
      2 * d.toSplitPinning.base.height j) ∧
    (∃ g, X.IsGauge g) ∧
    (IsTorus (subgroup θ).toGrp → IsOpen
      ((characterLattice.galoisRepresentation F K (subgroup θ)).asGroupHom.ker : Set (K ≃ₐ[F] K)))

end Langlands.Endoscopy.TwistedTransferFactor
