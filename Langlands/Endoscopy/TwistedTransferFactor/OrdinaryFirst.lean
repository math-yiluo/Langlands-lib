import Langlands.Endoscopy.TwistedTransferFactor.CanonicalFirst

/-! # The first term at the identity twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- At identity twist, the improved term exists uniquely exactly when the ordinary
first factor has a value. The value of the term satisfies the ordinary predicate
for the data obtained by pulling roots to the simply connected cover. -/
def OrdinaryFirstStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (A : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom A.cover.X.hom]
    [LocallyOfFiniteType A.cover.X.hom] {d : GaloisPinningData F (AlgebraicClosure F) A.cover}
    {B : TwistedPinning d (Iso.refl A.cover)}
    {a : splitCharacters F (AlgebraicClosure F) A.scTorus → (AlgebraicClosure F)ˣ}
    (X : SplittingFrame B (Iso.refl A.scTorus) A.scInclusion a)
    (s : Multiplicative (A.lattice (AlgebraicClosure F)) →* ℂˣ),
    let f := (CommGroupScheme.baseChange (toAlgebraicClosure F)).map A.scToTorus
    let aT := fun r => a (characterLattice.precompose f r)
    let t := scRestriction F (AlgebraicClosure F) A s
    IsADatum (characterLattice.galoisRepresentation F (AlgebraicClosure F) A.torus)
      (rootFinset (AlgebraicClosure F) A.inclusion) aT ∧
    ((∃! z, X.IsFirst t z) ↔ ∃ v, IsDeltaIValue F (AlgebraicClosure F) A d aT s v) ∧
    ∀ z, X.IsFirst t z → IsDeltaIValue F (AlgebraicClosure F) A d aT s z.value

end Langlands.Endoscopy.TwistedTransferFactor
