# Lifts of a cyclic module modulo an annihilator, traces and isolation

Let `R` be an algebra over a field `k`, `P` an `R`-module and `u ∈ P`. A *lift* of `u` is a
map `σ : P → R` with `σ x • u = x` for all `x`. It is *equivariant on* an `R`-module `N` if
`σ (a • x) • y = a • (σ x • y)` for all `a ∈ R`, `x ∈ P` and `y ∈ N`. Equivalently, the
elements `σ (a • x) - a σ x` act by zero on `N`. The module proves three facts about such
lifts. Together they give an element of `R` that projects traces onto multiplicity spaces
and kills inequivalent simple modules, without requiring `R` itself to be semisimple.

## Existence (`cyclicLift`, `CyclicLiftStatement`)

Let `Q` be a finite-dimensional `k`-module which is semisimple over `R`, and let
`j : P → Q` be an injective `R`-linear map with `R • u = P`. Then there is a `k`-linear lift
`σ : P → R` of `u` such that every `σ (a • x) - a σ x` annihilates `Q`.

Proof. Choose a `k`-basis `b₁, …, bₙ` of `Q`. The map `Φ : R → Qⁿ`, `a ↦ (a • bᵢ)ᵢ`, is
`R`-linear. Its image `T` is a submodule of the semisimple module `Qⁿ`, so `T` is semisimple.
`Φ a = 0` means that `a` kills every `bᵢ`, hence all of `Q`, hence `j u`, and so `u` because
`j` is injective. Therefore `Φ a ↦ a • u` is a well-defined surjection `g : T → P`, built
from `LinearMap.quotKerEquivRange` and `Submodule.liftQ`. By
`IsSemisimpleModule.lifting_property` it has an `R`-linear section `s`. Lift the values of
`s` on a `k`-basis of `P` to `R` and extend linearly. The resulting `σ` satisfies
`Φ (σ x) = s x`. So `σ x • u = g (s x) = x`, and
`Φ (σ (a • x) - a σ x) = s (a • x) - a • s x = 0`.

## Trace projection (`cyclicLiftTrace`, `CyclicLiftTraceStatement`)

Let `σ : P → R` be an additive lift of `u` which is equivariant on a finite-dimensional
module `N`. Then `Hom_R(P, N)` is finite-dimensional. For every `R`-linear `γ : N → N`,

`tr_k(y ↦ σ u • γ y | N) = tr_k(f ↦ γ ∘ f | Hom_R(P, N))`.

Proof. Evaluation at `u` is a map `E : Hom_R(P, N) → N`. The map `L : N → Hom_R(P, N)`
sends `y` to `x ↦ σ x • y`, which is `R`-linear by equivariance (`homOfLift`, `homOfLiftₗ`).
Then `L ∘ E` is the identity, `E ∘ L` is `σ u • -`, and `L ∘ γ ∘ E` is composition with
`γ`. The identity follows from `tr(AB) = tr(BA)`. It uses `evaluate` and `postcompose`
from `Langlands.Algebra.SplitCyclicModuleTrace`, where the same argument is made for an
`R`-linear section into the regular module.

## Isolation (`lift_smul_eq_zero`, `lift_equivariant_of_injective`)

Let `P` and `S` be simple `R`-modules that are not isomorphic, and let `σ` be equivariant on
`S`. Then `σ u` acts by zero on `S`: for `y ∈ S`, the map `x ↦ σ x • y` is an `R`-linear map
`P → S`, so it vanishes, and its value at `u` is `σ u • y`. Equivariance on a module passes
to every module mapping injectively into it.

## Origin

This is the module-theoretic content of choosing a Hecke function that acts on one
absolutely simple constituent and kills the others, as in R. Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
§1, printed p. 655. The formulation with a lift that is linear modulo an annihilator is
internal to the Library: it avoids constructing the image algebra of `R` and its quotients.
