import Langlands.Stabilization.Descent.StableCorrespondence
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessStatement

/-! # Rational conjugacy classes in a semisimple stable class in MW VI.5.1 -/

noncomputable section

open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.StableCorrespondence

open Global GroupScheme Endoscopy.SimultaneousTransfer

universe u

/-- A full centralizer with finite continuous first Galois cohomology. -/
def Space.FiniteCentralizerCohomology {k : Type u} [Field k] (A : Space k) (p : A.Point) : Prop :=
  ∃ m : SemisimpleModel A.twist p.val, HasFiniteGaloisH1 k (AlgebraicClosure k) m.Z

section Product

variable {F : Type u} [Field F] [NumberField F] {A : Space F} {V : Finset (Place F)}

/-- Product of the rational twisted conjugacy classes of the local points. -/
def rationalOrbit (p : Points A V) : Set (Points A V) :=
  {q | ∀ v : V, ∃ g, (rationalTwist (atCompletion A v).twist).conj g (p v).val = (q v).val}

/-- The indices for the invariant coefficient of a stable class. -/
def rationalClasses (O : Classes A V) : Set (Set (Points A V)) := rationalOrbit '' members O

end Product

/-- Partition of a stable class into rational classes. Finiteness follows from
finite first cohomology of the full centralizers and holds in particular on
the strongly regular locus. -/
def RationalSplittingStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (A : Space F) (V : Finset (Place F))
    (O : Classes A V),
    (⋃ C ∈ rationalClasses O, C) = members O ∧
    (rationalClasses O).PairwiseDisjoint id ∧
    ((∀ v, ∃ p ∈ (O v).val, (atCompletion A v).FiniteCentralizerCohomology p) →
      (rationalClasses O).Finite) ∧
    ((∀ v, ∃ p ∈ (O v).val, Nonempty (RegularModel (atCompletion A v).twist p.val)) →
      (rationalClasses O).Finite)

end Langlands.Stabilization.Descent.StableCorrespondence
