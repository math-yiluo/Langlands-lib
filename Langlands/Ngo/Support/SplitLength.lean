import Langlands.Geometry.Perverse.FiniteLength

/-! # Finite simple decompositions in the split case -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

/-- Orthogonal retracts with sum of projectors equal to the identity. -/
def RetractPartition {C : Type u} [Category.{v} C] [Preadditive C]
    {K : C} {I : Type w} [Fintype I] {S : I → C} (r : ∀ i, Retract (S i) K) : Prop :=
  (∑ i, (r i).r ≫ (r i).i = 𝟙 K) ∧ ∀ i j, i ≠ j → (r i).i ≫ (r j).r = 0

/-- Every subobject of the given object decomposes into finitely many simple
retracts. This list accounts for all simple quotients of subobjects. -/
def SplitLengthStatement : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C], LengthInduction C →
  ∀ K : C, (∀ A T : C, ∀ (i : A ⟶ K) (p : A ⟶ T),
    Mono i → Epi p → Simple T → IsSplitMono i ∧ IsSplitEpi p) →
  ∀ (L : C) (j : L ⟶ K), Mono j →
    ∃ (I : Type) (_ : Fintype I) (S : I → C) (r : ∀ i, Retract (S i) L),
      RetractPartition r ∧ (∀ i, Simple (S i)) ∧
      ∀ (A T : C) (i : A ⟶ L) (p : A ⟶ T), Mono i → Epi p → Simple T →
        ∃ t, Nonempty (T ≅ S t)

end Langlands.Ngo.Support
