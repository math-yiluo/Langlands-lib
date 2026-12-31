import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Finite.Sigma

/-! # Discrete parameters over one elliptic inducing pair, IX.8.4 (1)–(2) -/

noncomputable section
namespace Langlands.Stabilization.Local.Archimedean

universe e l a i d

/-- Data for one fixed elliptic pair. `L` indexes overlying Levi spaces,
`D` the discrete classes, `E` the imaginary twists. `A` is the relative real
split space for the discrete series in the elliptic triple. -/
structure DiscreteInduction (E : Type e) [AddCommGroup E] [Module ℝ E] where
  L : Type l
  [finite : Finite L]
  D : L → Type d
  A : L → Type a
  [add : ∀ j, AddCommGroup (A j)]
  [module : ∀ j, Module ℝ (A j)]
  [dim : ∀ j, FiniteDimensional ℝ (A j)]
  W : L → Type i
  [weyl : ∀ j, Finite (W j)]
  w : ∀ j, W j → A j ≃ₗ[ℝ] A j
  fixed : ∀ j r x, w j r x = x → x = 0
  allowed : L → Submodule ℝ E
  direction : L → Submodule ℝ E
  lift : ∀ j, allowed j →ₗ[ℝ] Module.Dual ℝ (A j)
  inj : ∀ j, Function.Injective (lift j)
  shift : ∀ j, W j → Module.Dual ℝ (A j)
  induced : ∀ j, D j → E → Prop
  unique : ∀ j ν π π', induced j π ν → induced j π' ν → π = π'
  central : ∀ j π ν, induced j π ν → ν ∈ allowed j
  discrete : ∀ j π (ν : allowed j), induced j π ν.val → ∃ r : W j,
    ∀ x, lift j ν ((w j r).symm x) - lift j ν x = shift j r x

attribute [instance] DiscreteInduction.finite DiscreteInduction.add DiscreteInduction.module
  DiscreteInduction.dim DiscreteInduction.weyl

namespace DiscreteInduction
variable {E : Type e} [AddCommGroup E] [Module ℝ E] (P : DiscreteInduction.{e,l,a,i,d} E)

def pairs : Set (Σ j, P.D j) := {q | ∃ ν, P.induced q.1 q.2 ν}

def triples : Set ((Σ j, P.D j) × E) := {q | P.induced q.1.1 q.1.2 q.2}

def plane (j : P.L) (ν : E) : Set E := {x | x - ν ∈ P.direction j}

def planes : Set (Set E) := (fun q => P.plane q.1.1 q.2) '' P.triples

end DiscreteInduction

/-- Finiteness in (2), including the parameters and affine subspaces. The
full parameter space occurs when the inducing pair itself is present. -/
def DiscreteInductionStatement : Prop :=
  ∀ {E : Type e} [AddCommGroup E] [Module ℝ E] (P : DiscreteInduction.{e,l,a,i,d} E),
    P.triples.Finite ∧ P.pairs.Finite ∧ P.planes.Finite ∧
    (∀ j π, P.induced j π 0 → P.direction j = ⊤ → Set.univ ∈ P.planes)

end Langlands.Stabilization.Local.Archimedean
