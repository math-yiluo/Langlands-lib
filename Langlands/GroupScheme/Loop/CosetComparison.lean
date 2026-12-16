import Langlands.GroupScheme.Loop.CosetMap
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Image of the loop cosets and comparison on field points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- Over any test algebra, the loop cosets give exactly the classes with a
trivializable disc torsor. -/
def CosetImageStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] (A : CommAlgCat.{u} k),
    Function.Injective (ofCoset G A) ∧
    ∀ x : Framed G A, Quotient.mk _ x ∈ Set.range (ofCoset G A) ↔
      Nonempty (Over.mk (𝟙 (discSpec A).left) ⟶ x.P.X)

/-- Comparison over finite fields for connected special fibre, and over
algebraically closed fields without a connectedness condition. -/
def FieldCosetComparisonStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (K : Type u) [Field K] [Algebra k K],
    (IsAlgClosed K ∨ (Finite K ∧ ConnectedSpace
      ((baseChange (Spec.algebraMap (PowerSeries K) (IsLocalRing.ResidueField (PowerSeries K)))).obj
        (discGroup G (CommAlgCat.of k K))).X.left)) →
      Function.Bijective (ofCoset G (CommAlgCat.of k K))

/-- The image on general tests and the resulting field point formula. -/
def CosetComparisonStatement : Prop :=
  CosetImageStatement.{u} ∧ FieldCosetComparisonStatement.{u}

end Langlands.GroupScheme.Loop
