import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.Basic

/-! # Uniform approximation on finite products with one compact support box -/

noncomputable section
namespace Langlands.Stabilization.Singular

set_option autoImplicit false

/-- Product functions supported in the indicated box, with a separate support
condition on every factor. -/
def boxProducts {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]
    (K : ∀ i, Set (X i)) : Set ((∀ i, X i) → ℂ) :=
  {f | ∃ g : ∀ i, C(X i, ℂ), (∀ i, Function.support ⇑(g i) ⊆ K i) ∧
    f = fun x => ∏ i, g i (x i)}

/-- The support box is chosen before the accuracy of the approximation. -/
def JointApproximationStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)]
    (f : (∀ i, X i) → ℂ), Continuous f → HasCompactSupport f →
    ∃ K : ∀ i, Set (X i), (∀ i, IsCompact (K i)) ∧ Function.support f ⊆ Set.pi Set.univ K ∧
      ∀ ε : ℝ, 0 < ε → ∃ g ∈ Submodule.span ℂ (boxProducts X K), ∀ x, ‖g x - f x‖ < ε

end Langlands.Stabilization.Singular
