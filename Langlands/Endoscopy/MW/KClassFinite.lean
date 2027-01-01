import Langlands.Endoscopy.MW.KStableClasses

/-! # Finiteness of rational classes and double cosets in a real stable class -/

namespace Langlands.Endoscopy.MW

/-- Both disjoint unions over the target components are finite, including
when the map from double cosets to rational classes has nontrivial fibres. -/
def KClassFiniteStatement : Prop :=
  ∀ (K : KSpace) (p : K.points), K.Semisimple p →
    Finite (Σ i, K.RationalClasses p i) ∧ Finite (Σ i, K.DoubleClasses p i)

end Langlands.Endoscopy.MW
