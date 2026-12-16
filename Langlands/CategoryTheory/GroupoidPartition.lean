import Langlands.CategoryTheory.GroupoidCardinality
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Additivity of weighted groupoid cardinality -/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe v u t w

/-- A groupoid partitioned into finitely many finite full subcategories
closed under isomorphism is finite, with cardinality the sum over the parts. -/
def PartitionStatement : Prop :=
  ∀ (C : Type u) [Category.{v} C] [IsGroupoid C] (I : Type t) [Fintype I]
    (P : I → ObjectProperty C), (∀ x : C, ∃! i, P i x) →
    (∀ (i : I) {x y : C}, (x ≅ y) → P i x → P i y) →
    ∀ h : ∀ i, IsFinite (P i).FullSubcategory,
      ∃ H : IsFinite C, ∀ (K : Type w) [Field K] (a : Weight C K),
        weightedCard H a = ∑ i, weightedCard (h i) (a.pullback (P i).ι)

end Langlands.GroupoidCardinality
