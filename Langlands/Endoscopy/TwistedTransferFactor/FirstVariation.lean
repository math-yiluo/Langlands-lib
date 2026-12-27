import Langlands.Endoscopy.TwistedTransferFactor.CanonicalFirst
import Langlands.Endoscopy.TwistedTransferFactor.RefinementChange
import Langlands.Endoscopy.TwistedTransferFactor.OrbitSign

/-! # Change of the improved first factor under twisted a-data -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Tests

variable {X : Type*} [AddCommGroup X] (R : Finset X) (n : X → ℂˣ)

/-- A restricted root of type R3 is twice a restricted root. -/
def IsTypeR3 (x : X) : Prop := ∃ z ∈ R, z + z = x

/-- The coroot-norm criterion of KS §3.4 for a restricted root to come from H. -/
def ComesFromH (x : X) : Prop :=
  (¬ IsTypeR3 R x ∧ n x = 1) ∨ (IsTypeR3 R x ∧ n x = -1)

/-- The two cases in the sign product (3.4.1). -/
def ContributesSign (x : X) : Prop :=
  (IsTypeR3 R x ∧ ComesFromH R n x) ∨ (¬ IsTypeR3 R x ∧ ¬ ComesFromH R n x)

end Tests

/-- The multiplier for the improved first factor, with the full restricted set and
no specialness condition on either choice of twisted a-data. -/
def FirstVariationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G}
    {a a' : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ}
    (X : SplittingFrame B θ i a) (Y : SplittingFrame B θ i a')
    (s : DualPoints ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T))
    (z z' : SplittingTerm F), X.IsFirst s z → Y.IsFirst s z' →
    let ρ := characterLattice.galoisRepresentation F (AlgebraicClosure F) (subgroup θ)
    let R := X.restrictedSet
    let n := fun x => s (ofAdd (X.corootSum x))
    ∀ (A A' : splitCharacters F (AlgebraicClosure F) (subgroup θ) → (AlgebraicClosure F)ˣ),
    IsADatum ρ R A → IsADatum ρ R A' →
    (∀ j, a (transportedRoot d X.e j) = A (X.restriction j)) →
    (∀ j, a' (transportedRoot d X.e j) = A' (X.restriction j)) →
    (∀ x ∈ R, IsSymmetric ρ x → (ContributesSign R n x ↔ n x = -1)) ∧
    (∀ x ∈ R, A' x / A x ∈ pmRootFieldUnits ρ x) ∧
    z'.value = z.value * ∏ O ∈ (orbits ρ R).filter
      (fun O => IsSymmetric ρ O.out ∧ ContributesSign R n O.out),
        rootSign ρ O.out (A' O.out / A O.out)

end Langlands.Endoscopy.TwistedTransferFactor
