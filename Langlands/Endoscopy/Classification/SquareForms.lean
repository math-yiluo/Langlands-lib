import Langlands.Endoscopy.Classification.IdentityUnitary
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Unitary.CharacterPositivity

/-! # Positive invariant forms from Hecke squares on the identity component -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis Hecke
open scoped ComplexOrder
universe u v w i g r o

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- Add a sign-weighted copy of a full Hecke square to kill its values
on the other component. -/
def identitySquare (χ : H.X →* ℂˣ) (hl : IsLocallyConstant (fun x => (χ x : ℂ)))
    (hn : ∀ x, x ∉ H.identity → (χ x : ℂ) = -1) (f : SchwartzBruhat H.X) : H.IdentityTest :=
  let a := TestFunction.convolution H.haar (TestFunction.adjoint f) f
  ⟨a + Character.weightedTest χ hl a, fun x hx => by
    change a x + (χ x : ℂ) * a x = 0
    rw [hn x hx, neg_one_mul, add_neg_cancel]⟩

/-- Positivity tested using full-group squares symmetrized into the
identity subgroup. The index-one case includes the trivial character. -/
def PositiveSquares (d : H.IdentityTest → ℂ) : Prop :=
  ∀ (χ : H.X →* ℂˣ), IsOpen (χ.ker : Set H.X) →
    ∀ (hl : IsLocallyConstant (fun x => (χ x : ℂ))), (∀ x, ‖(χ x : ℂ)‖ = 1) →
    ∀ (hn : ∀ x, x ∉ H.identity → (χ x : ℂ) = -1) (f : SchwartzBruhat H.X),
      0 ≤ d (H.identitySquare χ hl hn f)

end LocalGroup

/-- Repetitions in the list of irreducible representations are allowed. -/
def SquareFormsStatement : Prop :=
  (∀ (H : LocalGroup.{g}) [H.haar.Regular] [H.haar.IsMulRightInvariant] (J : Type o) [Fintype J]
    (V : J → SmoothRep.{0,g,r} ℂ H.X) (h : ∀ j, (V j).IsAdmissible),
    (∀ j, (V j).IsIrreducible) →
      (Character.IsPositiveType H.haar (∑ j, Character.distribution H.haar (V j).representation (h j)) ↔
        ∀ j, IsUnitarizable (V j).representation)) ∧
  (∀ (H : LocalGroup.{g}) [H.haar.Regular] [H.haar.IsMulRightInvariant],
    (H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) →
    ∀ (J : Type o) [Fintype J] (label : J → H.Irr.{g,r}),
      (H.PositiveSquares (fun f => ∑ j, H.theta (label j) f.val) ↔ ∀ j, H.Unitary (label j))) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    [(B.group x).haar.Regular] [(B.group x).haar.IsMulRightInvariant],
    0 < x.G.degree → ((B.group x).PositiveSquares (B.arthurTrace x) ↔ B.UnitaryMembers x)

end Langlands.Endoscopy.Classification
