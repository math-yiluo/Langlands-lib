import Langlands.Stabilization.Singular.OrbitalStage

/-! # Products of distributions bounded on each compact support -/

noncomputable section
namespace Langlands.Stabilization.Singular

set_option autoImplicit false

/-- Linearity and continuity for the supremum norm on each fixed compact support. -/
def IsStageFunctional {Y : Type} [TopologicalSpace Y] (D : (Y → ℂ) → ℂ) : Prop :=
  ∀ K : Set Y, IsCompact K → ∃ L : orbitalStage K →L[ℂ] ℂ, ∀ f, L f = D f.val

/-- A distribution given on pure products by multiplying the local values. -/
def IsProductFunctional {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (d : ∀ i, (X i → ℂ) → ℂ) (W : ((∀ i, X i) → ℂ) → ℂ) : Prop :=
  IsStageFunctional W ∧ ∀ f : ∀ i, C(X i, ℂ), (∀ i, HasCompactSupport ⇑(f i)) →
    W (fun x => ∏ i, f i (x i)) = ∏ i, d i (f i)

/-- Existence, uniqueness on joint tests and comparison by replacing one
local distribution and matching the corresponding slices of the two tests. -/
def SliceProductStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, Nonempty (X i)]
    (d : ∀ i, (X i → ℂ) → ℂ), (∀ i, IsStageFunctional (d i)) →
    (∃ W, IsProductFunctional d W) ∧
    (∀ W V, IsProductFunctional d W → IsProductFunctional d V →
      ∀ f, Continuous f → HasCompactSupport f → W f = V f) ∧
    ∀ (e : ∀ i, (X i → ℂ) → ℂ), (∀ i, IsStageFunctional (e i)) →
      ∀ (i : ι), (∀ j, j ≠ i → d j = e j) →
      ∀ W V, IsProductFunctional d W → IsProductFunctional e V →
      ∀ f g, Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
      (∀ x, d i (fun y => f (Function.update x i y)) = e i (fun y => g (Function.update x i y))) →
      W f = V g

end Langlands.Stabilization.Singular
