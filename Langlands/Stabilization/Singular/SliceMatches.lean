import Langlands.Stabilization.Singular.SliceProduct

/-! # Matching joint tests on products of different local spaces -/

noncomputable section
namespace Langlands.Stabilization.Singular
open Function
set_option autoImplicit false

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}
  [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  (d : ∀ i, (X i → ℂ) → ℂ) (e : ∀ i, (Y i → ℂ) → ℂ)

/-- At a single new index, compare the source and target local values for
all fixed values of the other variables. The set records the indices already changed. -/
def SliceMatchStep (p q : Finset ι × ((∀ j, X j ⊕ Y j) → ℂ)) : Prop :=
  Continuous p.2 ∧ HasCompactSupport p.2 ∧ Continuous q.2 ∧ HasCompactSupport q.2 ∧
  ∃ i ∉ p.1, q.1 = insert i p.1 ∧ ∀ z,
    d i (fun x => p.2 (update z i (Sum.inl x))) = e i (fun y => q.2 (update z i (Sum.inr y)))

/-- A chain of local correspondences, with the extreme tests read off by
restriction to the all-source and all-target parts of the product. -/
def HasSliceMatches (f : (∀ i, X i) → ℂ) (g : (∀ i, Y i) → ℂ) : Prop :=
  ∃ a b : (∀ j, X j ⊕ Y j) → ℂ, Continuous a ∧ HasCompactSupport a ∧
    f = (fun x => a (fun j => Sum.inl (x j))) ∧ g = (fun y => b (fun j => Sum.inr (y j))) ∧
    Relation.ReflTransGen (SliceMatchStep d e) (∅, a) (Finset.univ, b)

end

/-- One-variable matching equations imply agreement of product distributions
on joint tests, with no pure tensor hypothesis on either test. -/
def SliceMatchesStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, T2Space (X i)] [∀ i, T2Space (Y i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    (d : ∀ i, (X i → ℂ) → ℂ) (e : ∀ i, (Y i → ℂ) → ℂ),
    (∀ i, IsStageFunctional (d i)) → (∀ i, IsStageFunctional (e i)) →
    ∀ W V, IsProductFunctional d W → IsProductFunctional e V →
    ∀ f g, HasSliceMatches d e f g → W f = V g

end Langlands.Stabilization.Singular
