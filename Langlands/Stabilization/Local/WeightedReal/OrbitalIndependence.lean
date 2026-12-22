import Langlands.Endoscopy.TwistedSpace

/-! # Independence of orbital functionals on distinct conjugacy classes -/

noncomputable section

open Langlands.Endoscopy
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w x

/-- Linear independence of orbit-supported functionals on pairwise distinct
conjugacy classes in a topological twisted space.

The functionals `O t` live on a space of tests `V` whose elements are read as
functions on `X` through `ev`. Each `O t` vanishes on tests vanishing on the
`H`-conjugacy class of `p t`. A nonzero `O t` is detected by a test supported
in any prescribed neighbourhood of `p t`. Every class `p t` is locally closed.
Then a vanishing finite combination of functionals at pairwise
non-conjugate points has vanishing terms.

For orbital integrals on `M̃(ℝ)` the support condition and the detection
by tests near the point are properties of the integral over the class.
Local closedness of the classes is a hypothesis of the statement. -/
def OrbitalIndependenceStatement {M : Type u} {X : Type v} [Group M]
    [TopologicalSpace M] [TopologicalSpace X] (B : TwistedSpace M X) (H : Subgroup M)
    {T : Type w} {V : Type x} [AddCommGroup V] [Module ℂ V]
    (ev : V → X → ℂ) (p : T → X) (O : T → V →ₗ[ℂ] ℂ) : Prop :=
  B.IsTopological →
    (∀ t : T, IsLocallyClosed {q : X | B.IsConjugate H (p t) q}) →
    (∀ (t : T) (f : V), (∀ q : X, B.IsConjugate H (p t) q → ev f q = 0) → O t f = 0) →
    (∀ t : T, O t ≠ 0 → ∀ U ∈ 𝓝 (p t), ∃ f : V, Function.support (ev f) ⊆ U ∧ O t f ≠ 0) →
    ∀ (s : Finset T) (a : T → ℂ),
      (s : Set T).Pairwise (fun t t' => ¬ B.IsConjugate H (p t) (p t')) →
        ∑ t ∈ s, a t • O t = 0 → ∀ t ∈ s, a t • O t = 0

end Langlands.Stabilization.Local.WeightedReal
