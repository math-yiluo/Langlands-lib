# Traces of centrally covariant real tests on irreducible level-fixed constituents

This module continues `HarrisTaylorCMKottwitzSliceConstituent` and uses its notation. `D` is
central simple unitary data over a CM field `F` with totally real subfield `E`,
`σ = D.rationalInvolution`, and `C` is a set of Harris signature charts for `D`. `G₁` is the
norm-one part of the real group `G(ℝ)`, and `α a = π(a, 1)` (`quotientRealAction`) are the real
translations on `V = L²(ν)`, the `L²` space of the rational quotient `Λ \ (G₁ × G(𝔸_f))`. `J` is
a compact open subgroup of `G(𝔸_f)`, and `hpos` is a proof that the similitude multiplier is
positive on `G₁`.

A real test function `f : TestFunction σ χ` is *centrally covariant* (the Library's
`IsCentrallyCovariant D f`) if `f(z g) = χ(z) f(g)` for every `z` in the centre of `G(ℝ)`, not
only for the positive real scalars. Let `W` be a nonzero closed subspace of level-`J` vectors,
invariant and irreducible under `α`, and let `X_W` be the operator `y ↦ ∫ f(a) α(a) y dμ₁(a)`
on `W`. By Schur's lemma each central norm-one point `z` acts on `W` by a scalar `c_z`. If
`c_z ≠ χ(z)⁻¹` for some `z`, then `X_W = 0`. Otherwise the central norm-one points act on `W`
through `χ⁻¹`, and `HarrisTaylorCMKottwitzSliceConstituent` makes `W` a `RealRepresentation`
with central character `χ⁻¹`.

This is the step in Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties* (Invent. Math. 108, 1992), §4, printed pp. 660–661, where the spectral side (4.1)
retains only the automorphic representations whose central character on the real centre is
`χ⁻¹`, the central character for which the traces of the real test are prescribed (Lemma 3.2).
Here a centrally covariant test kills the other constituents.

## Definitions and results

* `integral_smul_action_eq_zero_of_scalar μ β f z c d hz hf hdc x`: let `μ` be a
  left-invariant measure on a group `G`, `β` a representation of `G` on a complex Banach space,
  and `z ∈ G` acting by the scalar `c`. If `f(z g) = d f(g)` for all `g` and `d c ≠ 1`, then
  `∫ f(g) β(g) x dμ(g) = 0` for every `x`.
* `exists_smul_of_commute α hα W hW hWirr hW0 z hz` (Schur's lemma for central points): let
  `α` be a unitary representation of `G` on a Hilbert space, and `W` a nonzero complete subspace
  that is invariant and irreducible under `α`. If `z` commutes with every element of `G`, then
  `z` acts on `W` by a scalar.
* `exists_hasDerivAt_scalarCharacter σ χ hχ`: for a continuous character `χ` of the centre of
  `G(ℝ)`, the function `t ↦ χ(e^t)` on the positive real scalars is differentiable at `0`.
* `HasNormOneCentralCharacter D μH ν hν W χ` (definition): the predicate that every central
  norm-one point `z` acts on `W` by `χ(z)`, that is, `α(z) x = χ(z) x` for all `x ∈ W`.
* `integral_eq_zero_of_not_hasNormOneCentralCharacter D μH ν hν W hW0 hW hWirr f hcov hω μ₁ y`:
  let `W` be a nonzero complete subspace of `V`, invariant and irreducible under `α`, and `f`
  centrally covariant. If `HasNormOneCentralCharacter D μH ν hν W χ⁻¹` fails, then
  `∫ f(a) α(a) y dμ₁(a) = 0` for every left-invariant measure `μ₁` on `G₁` and every `y ∈ W`.
  Neither the level nor `hpos` is needed here.
* `integral_levelFixed_eq_zero_or_realRepresentation D C μH ν hν J hpos hJ W hWJ hW0 hW hWirr
  hχ f hcov`: let `χ` be continuous and `f` centrally covariant. Then one of two cases holds.
  Either `∫ f(a) α(a) y dμ₁(a) = 0` for every left-invariant measure `μ₁` on `G₁` and every
  `y ∈ W`. Or there is a `RealRepresentation.{0, 0, 0, 0} D C` `ρ` with central character
  `χ⁻¹` and a unitary equivalence `e` from `W` to its space with `e (α a y) = ρ(a) (e y)` for
  `a ∈ G₁`.
* `exists_integral_traceClass_levelFixed ... μ₁ t htrace`: let `μ₁` be a left-invariant
  measure on `G₁`, and `t` a function on `RealRepresentation.{0, 0, 0, 0} D C`. Assume that every
  `P` with central character `χ⁻¹` satisfies `P.HasTrace μ₁ f (t P)`: the integrated action of
  `f` on `P` is trace class with trace `t P`. Then there is a trace-class operator `X_W` on `W`
  with `X_W y = ∫ f(a) α(a) y dμ₁(a)` for every `y ∈ W`. Moreover, either `X_W = 0`, or
  `operatorTrace X_W = t ρ` for some `ρ` with central character `χ⁻¹` that is unitarily
  equivalent to `W` on `G₁` as above.

## Proof of `integral_smul_action_eq_zero_of_scalar`

The substitution `g ↦ z g` preserves `μ` (Mathlib's `integral_mul_left_eq_self`). Since
`f(z g) β(z g) x = d f(g) · c β(g) x`, this gives
`∫ f(g) β(g) x dμ = (d c) ∫ f(g) β(g) x dμ`. As `d c ≠ 1`, the integral is zero.

## Proof of `exists_smul_of_commute`

Normalize a nonzero vector of `W` to a unit vector `w₀`. Since `z` commutes with `G`, its action
on `W` commutes with the action of `G` on `W`, so it is a bounded self-intertwiner. The
Library's `boundedIntertwiners_self_eq_smul` shows that such an intertwiner is a scalar.

## Proof of `exists_hasDerivAt_scalarCharacter`

The map `φ(t) = χ(e^t)` is a continuous homomorphism from `ℝ` to `ℂˣ`. It is continuous by the
Library's `continuous_positiveScalarCharacter`. By the Library's
`ContinuousCharacterReal.exists_eq_exp`, `φ(t) = e^{s t}` for some `s ∈ ℂ`, and this function
is differentiable. The same argument appears as a private lemma in the Library's
`HarrisKottwitzNormOnePacket`.

## Proof of `integral_eq_zero_of_not_hasNormOneCentralCharacter`

Some central norm-one point `z` and some `x ∈ W` have `α(z) x ≠ χ(z)⁻¹ x`. The point `z`
commutes with `G₁`, and `α` is unitary (`inner_quotientRealAction`). So
`exists_smul_of_commute` shows that `z` acts on `W` by a scalar `c`, and `c ≠ χ(z)⁻¹`, that is,
`χ(z) c ≠ 1`. Central covariance gives `f(z a) = χ(z) f(a)`. So
`integral_smul_action_eq_zero_of_scalar`, applied to the action of `G₁` on `W`, shows that the
integrals vanish.

## Proof of `integral_levelFixed_eq_zero_or_realRepresentation`

If `HasNormOneCentralCharacter D μH ν hν W χ⁻¹` holds, note that `χ⁻¹` is continuous. So it is
differentiable along the positive real scalars by `exists_hasDerivAt_scalarCharacter`, and
`exists_realRepresentation_levelFixed` applied to `χ⁻¹` gives `ρ` and `e`. Otherwise the
integrals vanish by `integral_eq_zero_of_not_hasNormOneCentralCharacter`.

## Proof of `exists_integral_traceClass_levelFixed`

In the first case of `integral_levelFixed_eq_zero_or_realRepresentation`, take `X_W = 0`, which
is trace class. In the second case, `htrace ρ` gives a trace-class integrated operator on the
space of `ρ` with trace `t ρ`. The Library's `exists_integral_traceClass_of_linearIsometryEquiv`
moves it along `e` to a trace-class operator on `W` with the same trace. That operator is
`y ↦ ∫ f(a) α(a) y dμ₁(a)`, because `e` intertwines `α` on `W` with `ρ` on `G₁`.

## Sources

* R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §3, Lemma 3.2, and §4, printed pp. 660–661,
  equation (4.1).
