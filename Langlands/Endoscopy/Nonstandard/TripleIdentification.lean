import Langlands.Endoscopy.Nonstandard.TripleTransfer

/-! # Uniqueness of the centralizer identifications of a nonstandard triple

`LeviTriple.IdentifiesCentralizers X Y Z e` asks for conjugators `g` and `h`
carrying `Y` and `Z` to the torus points `X` and `T.lieMap X`, such that each
centralizer direction `V` of `Y` and its image `e V` are carried to
corresponding torus points by the same conjugators. This module states that at
a regular toral point at most one linear isomorphism `e` has this property. -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open Weighted

/-- At a regular toral point `X`, two linear isomorphisms of rational Lie
centralizers that both identify the centralizers of `Y` and `Z` through toral
conjugators are equal. -/
def IdentifiesCentralizersUniqueStatement : Prop :=
  ∀ {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] {A B : DiagramPinned F K}
    (T : LeviTriple A B) (X : ToralPoint A.datum K), ToralRegular X →
    ∀ (Y : A.lie) (Z : B.lie) (e e' : centralizerLie A Y ≃ₗ[F] centralizerLie B Z),
      T.IdentifiesCentralizers X Y Z e → T.IdentifiesCentralizers X Y Z e' → e = e'

end Langlands.Endoscopy.Nonstandard
