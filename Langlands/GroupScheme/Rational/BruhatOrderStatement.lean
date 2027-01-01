import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Rational.PointDecomposition
import Langlands.GroupScheme.Rational.Statement
import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.Representation.Aubert.General.RationalWeylRootAction
import Mathlib.Algebra.BigOperators.Finprod

/-! # The finite-field Bruhat order formula -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Aubert.General.RationalPointFamily

namespace Langlands.GroupScheme

/-- The number of positive relative roots sent to negative roots by `w`,
counting each root with its adjoint weight multiplicity. -/
def weightedInversionNumber {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left] (ν : cocharacterLattice T) (w : relativeWeylGroup i) : ℕ :=
  ∑ᶠ α ∈ {α ∈ positiveRelativeRoots i ν |
    latticePairing T (schemeWeylCharacterAction i w α) ν < 0},
      Module.finrank k (weightSpace i α)

/-- The rational Bruhat decomposition counts the points of a connected
reductive group over a finite field by weighted inversions. -/
def BruhatOrderStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T),
    letI := hG.isAffineHom
    letI := hi.isSplitSubtorus.mono
    IsGenericCocharacter i ν →
      Nat.card (rationalPoints G) =
        Nat.card (RationalPoint.parabolic (CommGroupScheme.groupHom ν ≫ i)) *
          ∑ᶠ w : relativeWeylGroup i, Nat.card k ^ weightedInversionNumber i ν w

end Langlands.GroupScheme
