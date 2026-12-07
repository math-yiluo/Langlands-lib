# The identity germ constant along a square dilation ray

This module packages the Library's germ theory on the Lie algebra of a finite-dimensional
semisimple algebra `A` over a nonarchimedean local field `F` of characteristic zero into one
scalar per orbit and ray: the coefficient of the value at zero in the germ expansion of the
orbital integrals along `t^{2k} X`.

## Dilations

`scalarDilation s f` is the function `X ↦ f(s⁻¹ X)`.

- `scalarDilation_scalarDilation`: two dilations compose to the dilation by the product.
- `scalarDilation_pullback_conjugation`: dilation commutes with conjugation by a unit, because
  scalars are central.
- `comp_scalarDilation_mem_invariantSupportedIn`: if `D` is a conjugation-invariant distribution
  supported on the closure of the orbit of `X`, then `f ↦ D(scalarDilation s f)` is
  conjugation-invariant and supported on the closure of the orbit of `s⁻¹ X`. Invariance follows
  from the previous lemma. For the support, `Z ↦ s⁻¹ Z` maps the orbit of `X` onto the orbit of
  `s⁻¹ X` and is continuous, so it maps the closure into the closure.

## The modulus of a small scalar

`distribHaarChar_lt_one_of_norm_lt_one`: if `|t| < 1` for the Library's norm on `F`
(`LocalGalois.localNormedField`), then the additive Haar modulus of `t` is less than one. The
proof uses `distribHaarChar_eq_residueNormalizedAbsoluteValue`: the modulus is the
residue-normalized absolute value of `t`. If it were at least one, the same would hold for every
power `t^k`, but `t^k → 0` and the absolute value is continuous with value `0` at `0`.

## The ray germ constant

`exists_rayGermConstant`: let `X ∈ A`, let `ν` be a quotient measure on `C(X)\Aˣ` compatible
with a Haar measure on `Aˣ` and a right-invariant measure on the centralizer, for which the
orbital integrals at `X` converge, and let `|t| < 1`. Then there is `b ∈ ℂ` such that for every
Schwartz–Bruhat `f` the orbital integrals at `X` of `f(t^{2k} ·)` (in Lean
`scalarDilation (t⁻¹ ^ (2 * k)) f`) are, for all large `k`, the values at `a^{-k}` of a
polynomial whose constant coefficient is `b f(0)`. Here `a` is the Haar modulus of `t`.

The proof applies `exists_nilpotentGermDilationPolynomial` to the distributions
`R k = O_X ∘ scalarDilation (t⁻¹ ^ (2k))`:

- `R k` is invariant and supported on the orbit closure of `t^{2k} X`, by
  `orbitalDistribution_mem_invariantSupportedIn_of_isCompatible` and the dilation lemma above;
- `R (k + 1) = R k ∘ scalarDilation (t⁻¹ ^ 2)`, by composing dilations;
- the germ expansion hypothesis is `nilpotentGermExpansion`, with its finiteness and spanning
  inputs supplied by `lieAlgebraNilpotentInvariantSpanReduction` and
  `lieAlgebraNilpotentOrbitalConvergence`;
- each nilpotent orbital distribution is homogeneous under `scalarDilation (t⁻¹ ^ 2)` of some
  degree `d`, and of the form `f ↦ b f(0)` when `d = 0`, by `exists_nilpotentOrbitalDegree`.

`coeff_zero_eq_of_eventually_eval_eq_const`: if `0 < a < 1` and a polynomial takes the constant
value `c` at `a^{-k}` for all large `k`, its constant coefficient is `c`. The polynomial equals
the constant polynomial `c` by `germDilationPolynomial_eq_of_eventually_eval_eq`.

## Origin

The germ expansion is Harish-Chandra's, in the form the Library proves it on the Lie algebra
(`nilpotentGermExpansion`). Reading off the value at zero from the constant coefficient along a
dilation ray is the comparison of degree-zero terms in L. Clozel, *The fundamental lemma for
stable base change*, Duke Math. J. 61 (1990), §7, equations (7.4)–(7.5), printed p. 299.
