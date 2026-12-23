import Langlands.Stabilization.Descent.RegularVanishing
import Langlands.Stabilization.Descent.ArchimedeanDescent

/-! # Applying local induction before summing the regular auxiliary coefficients -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter RegularContribution

variable {W : Type*} [Group W] [TopologicalSpace W] {B C : TwistedMatrixLGroup W}
  {a : W → ComplexGL B.n} {b : W → ComplexGL C.n}
  {F : EndoscopicDatum C b} {V E : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I : V → Type*} [∀ v, Fintype (I v)]

/-- Local induction at a single global parameter. `upper` indexes the
outer Levi families, and `lower` gives the intermediate choices at one
place. The space index of an upper family is used throughout (1)–(4). -/
structure RegularInduction (B : TwistedMatrixLGroup W) (a : W → ComplexGL B.n)
    (F : EndoscopicDatum C b) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (I : V → Type*) where
  D : EndoscopicDatum B a
  upper : Finset (V → Submodule ℝ E)
  lower : ∀ v, Submodule ℝ E → Finset (I v)
  outer : (V → Submodule ℝ E) → StableSplitting
  inner : ∀ v, Submodule ℝ E → I v → StableSplitting
  induced : ∀ _ : V, Submodule ℝ E → ℂ
  orbital : ∀ v, I v → ℂ
  induction : ∀ Z ∈ upper, ∀ v, induced v (Z v) =
    ∑ l ∈ lower v (Z v), (inner v (Z v) l).factor * orbital v l
  data : (∀ v, I v) → Option (RegularContribution B a F V E)
  excluded : ∀ l, data l = none → ∀ Z ∈ upper, ¬ ∀ v, l v ∈ lower v (Z v)
  included : ∀ l r, data l = some r → r.D = D ∧
    (∀ Z, Z ∈ r.s.upper ↔ Z ∈ upper ∧ ∀ v, l v ∈ lower v (Z v)) ∧
    ∀ Z ∈ r.s.upper, (outer Z).factor * ∏ v, (inner v (Z v) (l v)).factor =
      (r.s.term r.k Z (r.T Z) : ℂ)

namespace RegularInduction

variable (p : RegularInduction B a F E I)

/-- Contribution at one parameter to (1) of MW VI.6.10. -/
def initial : ℂ :=
  (iLevi p.D F : ℂ) * ∑ Z ∈ p.upper, (p.outer Z).factor * ∏ v, p.induced v (Z v)

/-- Contribution at one parameter to (3) for the intermediate family `l`. -/
def grouped (l : ∀ v, I v) : ℂ := weight (p.data l) * ∏ v, p.orbital v (l v)

end RegularInduction

/-- The passage from (1) to (3) in MW VI.6.10 by the local induction
formula, with summation over an arbitrary global parameter set. -/
def RegularInductionStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {B C : TwistedMatrixLGroup W}
    {a : W → ComplexGL B.n} {b : W → ComplexGL C.n} {F : EndoscopicDatum C b}
    {V E : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {I : V → Type*} [∀ v, Fintype (I v)],
    (∀ p : RegularInduction B a F E I, p.initial = ∑ l, p.grouped l) ∧
    ∀ {P : Type*} (f : P → RegularInduction B a F E I),
      (∀ l, Function.HasFiniteSupport (fun x => (f x).grouped l)) →
      (∑ᶠ x, (f x).initial) = ∑ l, ∑ᶠ x, (f x).grouped l

end Langlands.Stabilization.Descent
