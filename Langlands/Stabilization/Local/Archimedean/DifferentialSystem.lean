import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Complex.Basic

/-! # Arthur's differential equations for weighted orbital integrals, MW IX.1.2

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.2, printed
pp. 983–985. For a Levi space `M̃` of `G̃` over `ℝ` and a maximal twisted torus `T̃` of `M̃`,
Arthur's operators `δ^L̃_M̃(z)`, for `L̃ ∈ 𝓛(M̃)` and `z ∈ 𝔷(L)`, are differential operators on
`T̃_{G̃-reg}(ℝ)` with smooth coefficients such that, for every `z ∈ 𝔷(G)`,
`I^G̃_M̃(γ, ω, z f) = ∑_{L̃ ∈ 𝓛(M̃)} δ^L̃_M̃(γ, z_L̃) I^G̃_L̃(γ, ω, f)` (IX.1.2 (1)).

The data are abstract: the Levi spaces containing `M̃` form a finite partial order, each
centre `𝔷(L)` is a subalgebra of `Sym(𝔱)` through `z ↦ z_T`, the operators form a ring acting on
a module of functions, and the weighted orbital integrals are functions of the tests. The
statements are uniqueness of the operators, the case `L̃ = M̃` (IX.1.2 (2)) and the product
formula IX.1.2 (3). -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y

/-- The data of IX.1.2 for a Levi space `M̃` and a maximal twisted torus `T̃` of `M̃`, with
all functions and operators restricted to `T̃_{G̃-reg}(ℝ)`.

* `Levi` is the set `𝓛(M̃)` of Levi spaces containing `M̃`, ordered by inclusion.
* `Sym` is `Sym(𝔱) = 𝔷(T)`, and `centre L` is the image of `𝔷(L)` under `z ↦ z_T`, so that
  `z ↦ z_L` for `L ≤ L'` is the inclusion `centre L' ≤ centre L`.
* `Op` is the algebra `Diff^∞(T̃_{G̃-reg}(ℝ))^{ω-inv}` and `Fun` the space
  `C^∞(T̃_{G̃-reg}(ℝ))^{ω-inv}` on which it acts.
* `Test L` is the space of tests on `L̃(ℝ)`, with the action of `𝔷(L)`.
* `integral L L' f` is the function `γ ↦ I^{L̃'}_{L̃}(γ, ω, f)` for a test `f` on `L̃'(ℝ)`.
* `detects`: the germs of the orbital integrals `I^{L̃}_{L̃}(·, ω, f)` are all germs of
  `ω`-invariant smooth functions, so only the zero operator kills all of them. -/
structure DifferentialSystem where
  Levi : Type u
  [order : PartialOrder Levi]
  [fintype : Fintype Levi]
  Sym : Type v
  [symRing : CommRing Sym]
  [symAlgebra : Algebra ℂ Sym]
  centre : Levi → Subalgebra ℂ Sym
  centre_anti : ∀ {L L' : Levi}, L ≤ L' → centre L' ≤ centre L
  Op : Type w
  [opRing : Ring Op]
  Fun : Type x
  [funGroup : AddCommGroup Fun]
  [funModule : Module Op Fun]
  Test : Levi → Type y
  [testGroup : ∀ L, AddCommGroup (Test L)]
  [testModule : ∀ L, Module (centre L) (Test L)]
  integral : Levi → (L' : Levi) → Test L' → Fun
  detects : ∀ (L : Levi) (D : Op), (∀ f : Test L, D • integral L L f = 0) → D = 0

attribute [instance] DifferentialSystem.order DifferentialSystem.fintype
  DifferentialSystem.symRing DifferentialSystem.symAlgebra DifferentialSystem.opRing
  DifferentialSystem.funGroup DifferentialSystem.funModule DifferentialSystem.testGroup
  DifferentialSystem.testModule

namespace DifferentialSystem

variable (S : DifferentialSystem.{u,v,w,x,y})

/-- The Levi spaces `L''` with `L ≤ L'' ≤ L'`, that is `𝓛^{L̃'}(L̃)`. -/
def between (L L' : S.Levi) : Finset S.Levi :=
  Finset.univ.filter fun L'' => L ≤ L'' ∧ L'' ≤ L'

/-- Arthur's differential equations IX.1.2 (1) for a family `δ L L' z = δ^{L̃'}_{L̃}(z)`: for
`L ≤ L'`, `z ∈ 𝔷(L')` and a test `f` on `L̃'(ℝ)`,
`I^{L̃'}_{L̃}(γ, ω, z f) = ∑_{L ≤ L'' ≤ L'} δ^{L̃''}_{L̃}(γ, z_{L''}) I^{L̃'}_{L̃''}(γ, ω, f)`. -/
def SolvesEquations (δ : S.Levi → S.Levi → S.Sym → S.Op) : Prop :=
  ∀ L L' : S.Levi, L ≤ L' → ∀ (z : S.centre L') (f : S.Test L'),
    S.integral L L' (z • f) = ∑ L'' ∈ S.between L L', δ L L'' z • S.integral L'' L' f

end DifferentialSystem

open DifferentialSystem

/-- Arthur's operators are determined by the equations IX.1.2 (1): two solutions agree on
`𝔷(L')` for every pair `L ≤ L'`. -/
def EquationUniquenessStatement : Prop :=
  ∀ (S : DifferentialSystem.{u,v,w,x,y}) (δ δ' : S.Levi → S.Levi → S.Sym → S.Op),
    S.SolvesEquations δ → S.SolvesEquations δ' →
    ∀ L L' : S.Levi, L ≤ L' → ∀ z ∈ S.centre L', δ' L L' z = δ L L' z

/-- IX.1.2 (2): if the orbital integrals on `L̃` satisfy `I^{L̃}(γ, ω, z f) = ∂_{z_T} I^{L̃}(γ, ω, f)`
for an operator-valued map `∂`, then `δ^{L̃}_{L̃}(z) = ∂_{z_T}` on `𝔷(L)`. -/
def EquationDiagonalStatement : Prop :=
  ∀ (S : DifferentialSystem.{u,v,w,x,y}) (δ : S.Levi → S.Levi → S.Sym → S.Op),
    S.SolvesEquations δ → ∀ (L : S.Levi) (d : S.Sym → S.Op),
    (∀ (z : S.centre L) (f : S.Test L), S.integral L L (z • f) = d z • S.integral L L f) →
    ∀ z ∈ S.centre L, δ L L z = d z

/-- IX.1.2 (3): for `L ≤ L'` and `z, z' ∈ 𝔷(L')`,
`δ^{L̃'}_{L̃}(z z') = ∑_{L ≤ L'' ≤ L'} δ^{L̃''}_{L̃}(z_{L''}) ∘ δ^{L̃'}_{L̃''}(z')`. -/
def EquationProductStatement : Prop :=
  ∀ (S : DifferentialSystem.{u,v,w,x,y}) (δ : S.Levi → S.Levi → S.Sym → S.Op),
    S.SolvesEquations δ → ∀ L L' : S.Levi, L ≤ L' → ∀ z ∈ S.centre L', ∀ z' ∈ S.centre L',
    δ L L' (z * z') = ∑ L'' ∈ S.between L L', δ L L'' z * δ L'' L' z'

/-- The three consequences of Arthur's differential equations proved in IX.1.2. -/
def DifferentialSystemStatement : Prop :=
  EquationUniquenessStatement.{u,v,w,x,y} ∧ EquationDiagonalStatement.{u,v,w,x,y} ∧
    EquationProductStatement.{u,v,w,x,y}

end Langlands.Stabilization.Local.Archimedean
