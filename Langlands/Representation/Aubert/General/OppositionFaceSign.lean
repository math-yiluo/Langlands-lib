import Langlands.Representation.Aubert.General.FaceLongest
import Langlands.Representation.Aubert.General.FaceOrientation
import Langlands.Group.RelativeWeylAssociatedSubsetEquiv

/-! # Orientation factors for opposition and maximal refinements -/

open Finset Langlands.Group.RelativeWeylIndexing
universe u v w

namespace Langlands.Aubert.CutComplex

/-- The orientation factors for the ambient opposition permutation can be chosen
simultaneously, with value one on the maximal proper faces. -/
def OppositionFaceSignStatement : Prop :=
  ∀ (B : Type u) [LinearOrder B] [Fintype B] (W : Type v) [Group W] [Fintype W]
    (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    ∃ ρ : Finset B → ℂ, (∀ I, ρ I ≠ 0) ∧
      (∀ I, I.card + 1 = Fintype.card B → ρ I = 1) ∧
      ∀ (K : Finset B) (a : B) (_ : a ∈ K) (κ : Type w) [LinearOrder κ] [Fintype κ]
        (e : κ ↪ B) (b : κ),
        face e ∅ = univ \ associatedSubset cs K →
        face e {b} = univ \ associatedSubset cs (K.erase a) →
        sign (univ \ K.erase a) a * ρ (K.erase a) * faceSign e {b} = ρ K

end Langlands.Aubert.CutComplex
