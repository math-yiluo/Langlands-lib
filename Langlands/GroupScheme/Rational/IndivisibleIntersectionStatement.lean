import Langlands.GroupScheme.Rational.ClosedRootSubsetStatements

/-! # The ambient roots in Renard V.4.2(ii) -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- The literal reading of Renard V.4.2(ii), testing closure inside `Σ_∅`.
The group and intersection predicates are exactly those for the full system. -/
def IndivisibleUnipotentRootSubsetGroupIntersectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i),
    haveI := hG.isAffineHom
    haveI := hi.isSplitSubtorus.mono
    ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
      ∀ S X : Set (characterLattice T),
        IsClosedRootSubset (RelativeRoot.indivisibleRoots i) S →
        IsUnipotentRootSubset i ν (RelativeRoot.indivisibleRoots i) X →
        ∀ (H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of k)))
          (h₁ : H₁ ⟶ G) (h₂ : H₂ ⟶ G) (h₃ : H₃ ⟶ G),
          IsRootSubsetGroup i S h₁ → IsRootSubsetUnipotentGroup i X h₂ →
          IsRootSubsetUnipotentGroup i (S ∩ X) h₃ → HasReducedPointIntersection h₁ h₂ h₃

/-- The distinction between testing closure among indivisible roots and testing it
among all roots, for the reduced-point intersection with a unipotent subgroup. -/
def IndivisibleIntersectionCounterexampleStatement : Prop :=
  (¬ IndivisibleUnipotentRootSubsetGroupIntersectionStatement.{u}) ∧
    UnipotentRootSubsetGroupIntersectionStatement.{u}

end Langlands.GroupScheme
