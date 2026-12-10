# Proof of the reduction of Mœglin–Waldspurger §I.6.2, Lemma (i)

Source: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.6.2, proof of (i), printed pp. 618–621.

The module proves `spehDiscretePairReduction : SpehDiscretePairReductionStatement`: the two
input statements of the module `SpehDiscretePairInputs`, `SpehDiscretePairSimplePoleStatement`
(at most a simple pole) and `SpehDiscretePairResidueStatement` (vanishing residue), imply
`SpehDiscretePairHolomorphyStatement`. This is MW's induction on the length of the Speh block
(p. 618, "On va démontrer (i) par récurrence sur a"), together with the passage from "the
residue `N` is zero" to "`N(σ, π_{a+1}, s)` is holomorphic at `s = 0`" (p. 620). MW leave that
passage implicit; in the Library it is a cancellation of a polar factor in a rational
presentation, carried out by the theorems below.

## The polar polynomial

For indices `i ≠ j` of `Fin m` and `a ∈ ℂ`, `polarPolynomial i j a` is the linear polynomial
`X_j − a X_i`. Its coefficient of `X_j` is `1` (`coeff_polarPolynomial_single`), and it is
irreducible (`irreducible_polarPolynomial`, by Mathlib's
`MvPolynomial.irreducible_of_totalDegree_eq_one`: total degree one, and a common divisor of its
coefficients divides `1`).

Write `q` for the residue cardinality of `T` and `Z(t) = (q^{−t_k})_k` for `parameterSpectral T t`.

* `log_residueCardinality_pos`: `0 < log q`.
* `spectralPoint_eq_exp`: `q^{−x} = exp(−x log q)`.
* `eval_polarPolynomial`: with `a = exp(c log q)`,
  `polarPolynomial i j a` evaluated at `Z(t)` equals `q^{−t_j} · (1 − q^{−((t_i − t_j) − c)})`.
  So on the parameter torus the polar factor `1 − q^{c − (t_i − t_j)}` of the simple-pole
  relation is a unit times an irreducible polynomial in the coordinates.
* `regularEval_parameterRegularCoordinate_inv`: the inverse of the regular coordinate `j` takes
  the value `q^{t_j}` at `t`.
* `eq_of_spectralPoint_eq_one`: if `‖x‖ < 2π / log q` and `q^{−x} = 1` then `x = 0`
  (`Complex.exp_eq_one_iff`: `−x log q = 2πik` with `k` an integer, and `k ≠ 0` would force
  `‖x‖ log q ≥ 2π`).

## Presentations

* `continuous_denAt`: the denominator of a rational family is continuous in the parameter
  (from `analyticOnNhd_regularEval`).
* `isNormalizedPresentation_of_cross_eq`: if `P` is a presentation of `N(σ, π, ·)`
  (`IsNormalizedPresentation`) and a rational family `R` satisfies
  `R.den(t) · P.num(t) = P.den(t) · R.num(t)` for every `t`, then `R` is a presentation of
  `N(σ, π, ·)`, with the same pair factors and the same self-dual unnormalized presentation as
  `P`. Proof: the required identity `(n(t) · U.den(t)) · R.num(t) = (R.den(t) · d(t)) · U.num(t)`,
  where `n`, `d` are the normalizing numerator and denominator and `U` the unnormalized
  presentation, is the cross relation of the scaled families `R.scale n 1` and `U.scale d 1`
  (`RationalFamily.scale`, with `normalizingNumeratorRegular` and
  `normalizingDenominatorRegular`). Near a point where `P.den` does not vanish, this cross
  relation follows by multiplying with `P.den(t)` and using the two given identities; by
  `RationalFamily.cross_eq_of_eventually_cross_eq` it then holds at every parameter.

## Cancellation of a simple polar factor

`isNormalizedHolomorphicAt_of_simplePole_of_residue`. Let `i ≠ j`, let `P₀` be a presentation
of `N(σ, π, ·)` and `Q` a rational family regular at `s` with
`P₀.den(s') · Q.num(s') = Q.den(s') · (1 − q^{−((s'_i − s'_j) − (s_i − s_j))}) · P₀.num(s')` for
all `s'`. Assume that `Q.num(t) = 0` at every `t` with `t_i − t_j = s_i − s_j` at which `Q` is
regular. Then `N(σ, π, ·)` is holomorphic at `s`. The proof:

1. Put `c = s_i − s_j` and `pol = polarPolynomial i j (exp(c log q))`, irreducible and zero at
   `Z(s)`. On the open set `U` of the `t` with `Q.den(t) ≠ 0` and
   `‖(t_i − t_j) − c‖ < 2π / log q`, which contains `s`, a zero `t` of `pol ∘ Z` satisfies
   `q^{−((t_i − t_j) − c)} = 1`, hence `t_i − t_j = c` by `eq_of_spectralPoint_eq_one`, hence
   `Q.num(t) = 0` by hypothesis.
2. So every scalar test of the fixed numerator of `Q` vanishes on the zeros of `pol` in `U`, and
   `exists_regular_quotient_of_vanishing` (module `ParameterPolynomialCoordinates`) divides it by
   the regular function `pol(Z)`. The function `pol(Z)` does not vanish identically: at the point
   `t₁` obtained from `s` by adding `π / log q` to the coordinate `i` its value is
   `q^{−t₁,j}(1 − q^{−π/log q}) ≠ 0`. By
   `exists_polynomial_operator_quotient_of_parameter_tests` the fixed numerator of `Q` is
   `pol(Z)` times a polynomial operator family `A`.
3. Give `Q` the denominator `pol(Z) · Q.den` (the family `Q₁`; the product does not vanish
   identically, since `{pol(Z) ≠ 0}` is dense by `dense_regularEval_ne_zero` and
   `{Q.den ≠ 0}` is open and contains `s`). `RationalFamily.exists_quotient` (module
   `AffineQuotientPresentation`), applied with the affine data of `id` and `permutedParameter σ`,
   gives a family `Q'` with `Q.num(t) = pol(Z(t)) · Q'.num(t)`.
4. Let `R` be `Q'` with denominator `Q.den · Z_j⁻¹`, so `R.den(t) = Q.den(t) q^{t_j}`, which is
   nonzero at `s`. Where `pol(Z(t)) = q^{−t_j}(1 − q^{−((t_i − t_j) − c)}) ≠ 0`, which holds near
   any point where it holds, dividing the given relation by this factor gives
   `R.den(t) · P₀.num(t) = P₀.den(t) · R.num(t)`; by
   `RationalFamily.cross_eq_of_eventually_cross_eq` this holds at every `t`.
5. `isNormalizedPresentation_of_cross_eq` shows that `R` is a presentation of `N(σ, π, ·)`, and
   it is regular at `s`.

## The induction

`spehDiscretePairReduction`. Fix the data of `SpehDiscretePairHolomorphyStatement` up to the
length index `k` and argue by strong induction on `k` (`Nat.strong_induction_on`). The induction
hypothesis is exactly `SpehDiscretePairHolomorphicBelow … k`. At a point `s` with
`IsSpehDiscretePairPoint … k s`, `SpehDiscretePairSimplePoleStatement` gives `P₀` and `Q` with
the simple-pole relation for the transposition of `Fin 2`. Apply the cancellation theorem with
`i = 0`, `j = 1`. For its hypothesis, let `t` be a point with `t_0 − t_1 = s_0 − s_1` at which
`Q` is regular. Then `t` satisfies `IsSpehDiscretePairPoint … k t` (the isomorphism condition
involves `s` only through `Im(s_0 − s_1)`, and the real condition only through
`Re s_0 − Re s_1`), and the relation of `P₀` and `Q` is the simple-pole relation at `t`. So
`SpehDiscretePairResidueStatement` gives `Q.value t = 0`, and `Q.num t = Q.den(t) · Q.value t = 0`.
