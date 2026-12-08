# Holomorphic exponential families of smooth archimedean functions

Let `Λ₁, …, Λᵣ` be smooth complex functions on the archimedean group `GL_n(F ⊗ ℝ)` of a number
field `F`. For `ν ∈ ℂʳ` and a smooth function `φ`, the module forms the smooth function
`expMul Λ ν φ = exp(∑ⱼ νⱼ Λⱼ) φ` (`expMul_apply`) and proves
`differentiable_envelopingAction_expMul`: for every element `u` of the universal enveloping
algebra `EnvelopingAlgebra F n` and every point `g`, the value
`(envelopingAction F n u (expMul Λ ν φ))(g)` is an entire function of `ν`.

This is the archimedean input for the holomorphy in `ν` of the action of the enveloping algebra
on flat families of induced sections, whose restrictions to archimedean slices have exactly this
form with `Λⱼ = log ‖tⱼ‖` (the logarithms of the Iwasawa norms).

## Contents

- `expSmooth f` is `exp ∘ f` and `smoothMul f h` the pointwise product, as elements of
  `SmoothFunctions F n`.
- `smoothDifferential_smoothMul_apply` is the Leibniz rule and
  `smoothDifferential_expSmooth_apply` the chain rule `X(exp f) = exp(f) · X f` for the
  directional differential `smoothDifferential F n X` along an element `X` of the real Lie
  algebra.
- `IsEntireExpFamily Λ G` says that `G ν = exp(∑ⱼ νⱼ Λⱼ) ∑ᵢ qᵢ(ν) φᵢ` for finitely many entire
  functions `qᵢ : ℂʳ → ℂ` and fixed smooth functions `φᵢ`. The family `ν ↦ expMul Λ ν φ` is of
  this kind (`isEntireExpFamily_expMul`), and the class is closed under sums and scalar
  multiples.

## Proof as implemented

1. *Directional derivatives* (`IsEntireExpFamily.map_smoothDifferential`). By the Leibniz and
   chain rules, `X` sends `exp(∑ⱼ νⱼ Λⱼ) ∑ᵢ qᵢ(ν) φᵢ` to
   `exp(∑ⱼ νⱼ Λⱼ) (∑ᵢ qᵢ(ν) X φᵢ + ∑ᵢ ∑ⱼ νⱼ qᵢ(ν) (X Λⱼ) φᵢ)`. The coefficients `qᵢ(ν)` and
   `νⱼ qᵢ(ν)` are entire, so the result is again an entire exponential family, indexed by
   `ι ⊕ (ι × Fin r)`.
2. *The enveloping algebra* (`IsEntireExpFamily.map_envelopingAction`). Induction over the
   enveloping algebra (`Langlands.Archimedean.InfinitesimalCharacter.envInduction`): scalars act
   by scalar multiplication; a generator `z ⊗ X` of the complexified Lie algebra acts by `z`
   times the directional derivative along `X`, covered by step 1 (and sums of such tensors by
   additivity); a product `a b` acts by applying `b` and then `a`, and a sum `a + b` by adding
   the two actions, so both preserve the class by the induction hypotheses.
3. *Evaluation* (`IsEntireExpFamily.differentiable_eval`). At a fixed point `g`, the value of an
   entire exponential family is `exp(∑ⱼ νⱼ Λⱼ(g)) ∑ᵢ qᵢ(ν) φᵢ(g)`, an entire function of `ν`.
   Applying this to the family of step 2 for `ν ↦ expMul Λ ν φ` gives
   `differentiable_envelopingAction_expMul`.
