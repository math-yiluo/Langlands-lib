import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Representation.Aubert.Twisted.Extension

/-! # The two extensions in binary induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Aubert.Twisted Langlands.Induction

universe g r o
namespace LocalGroup
variable (H : LocalGroup.{g}) (D : IndexTwo H.identity.toSubgroup)
    (χ : H.identity.toSubgroup →* ℂˣ)

/-- The two possible actions of the chosen reflection. -/
def reflectionSign (b : Bool) : ℂ := if b then -1 else 1

/-- The class of an actual one-dimensional extension with a prescribed
value on the reflection. -/
def BinaryExtension (j : H.Irr.{g,r}) (s : ℂ) : Prop :=
  Nonempty (H.model j ≃ₗ[ℂ] ℂ) ∧
  (∀ (t : H.identity.toSubgroup) v, (H.model j).representation t.val v = (χ t : ℂ) • v) ∧
  ∀ v, (H.model j).representation D.ε v = s • v

abbrev binaryInduced := smoothInduced H.identity.toSubgroup (characterRepresentation χ)

/-- A splitting of smooth induction with specified eigenvalues for
left translation by the reflection. -/
def BinaryDecomposition {J : Type o} [Fintype J] (label : J → H.Irr.{g,r})
    (sign : J → ℂ) : Prop :=
  ∃ d : Summands (H.binaryInduced χ) (fun j => (H.model (label j)).representation),
    ∀ j v x, eval _ _ (d.inc j v) (D.ε * x) = sign j * eval _ _ (d.inc j v) x

end LocalGroup
open LocalGroup

/-- Smooth induction of an invariant torus character splits, with the
same sign formula after indexing the two extensions by occurrences. -/
def BinaryDoubleStatement : Prop :=
  ∀ (H : LocalGroup.{g}) (D : IndexTwo H.identity.toSubgroup)
    (χ : H.identity.toSubgroup →* ℂˣ), IsOpen (χ.ker : Set H.identity.toSubgroup) →
    (∀ t, χ (D.conjugation t) = χ t) →
    (∃ label : Bool → H.Irr.{g,r}, Function.Injective label ∧
      ∀ b, H.BinaryExtension D χ (label b) (reflectionSign b)) ∧
    ∀ {J : Type o} [Fintype J] (b : J ≃ Bool) (label : J → H.Irr.{g,r}) (sign : J → ℂ),
      (∀ j, sign j = reflectionSign (b j)) → (∀ j, H.BinaryExtension D χ (label j) (sign j)) →
      H.BinaryDecomposition D χ label sign

end Langlands.Endoscopy.Classification
