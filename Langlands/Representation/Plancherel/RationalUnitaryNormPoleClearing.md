# Clearing unitary poles from a norm identity

This module proves an algebraic form of the pole-order argument in
Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed p. 312, which refers to the argument of
Corollary V.2.3, printed p. 294 (`waldspurger-2003-plancherel`). There, near a
unitary point, the Plancherel density `µ` vanishes along root hyperplanes to
even orders `n(α)`. The products of the linear forms with exponents
`n(α)/2` make the opposite intertwining operators holomorphic. The proof uses
the norm identity `µ(ω_λ) ‖J(ω_λ) v‖² = const · ‖v‖²` on the unitary axis.

The module works on the actual unramified characters `X` of a connected
reductive group scheme `G` over a nonarchimedean local field. It uses the
regular function algebra `R` (a Laurent polynomial ring, hence a unique
factorization domain) and the unitary characters `Xu`. Pole factors are the
Library's `RationalUnitaryBasisPole`: powers of the first coordinate root
`X₀ - a`, `|a| = 1`, in an integral basis of the valuation image. The module
does not identify these roots with roots of a group. It chooses the clearing
product from the operator side, so evenness of the density's zero orders is
never used.

## Simple roots

- `RationalUnitaryBasisPole.root` is the root `X₀ - a` without its
  multiplicity, and `factor_eq_root_pow` records `factor = root ^ multiplicity`.
- `RationalUnitaryBasisPole.root_prime`: every such root is prime in `R`. It
  is the image of the Laurent coordinate root, which is prime by
  `finiteLaurentCoordinateRoot_prime`, under the algebra isomorphism
  `rationalUnramifiedBasisLaurentEquiv`.
- `rationalUnitarySimplePoles` splits each pole of a list into copies of its
  root with multiplicity one. `rationalUnitaryPoleProduct_simplePoles` shows
  that the product is unchanged, and `multiplicity_of_mem_simplePoles` that
  each entry's factor is its root.

## Removing roots that divide the operator

`TestDivides a N` says that the regular scalar `a` divides every scalar
linear test `z ↦ ℓ (N z v)` of the operator family `N`.

- `exists_quotient_of_testDivides`: for nonzero `a` and polynomial `N`, this
  gives a polynomial operator `N'` with `N = a • N'`. It applies
  `exists_polynomial_operator_quotient_of_linear_tests`; the nonzero locus of
  `a` is dense by `rationalUnramifiedRegular_dense_nonzero_on_open`.
- `exists_minimal_poleQuotient`: for a list of poles `rs` and a polynomial
  operator `N`, the list splits as `qs` and `ts` with
  `∏ rs = ∏ qs · ∏ ts`, and `N = (∏ ts) • N₁` for a polynomial `N₁`. Every
  entry of `qs` comes from `rs`, and no factor of an entry of `qs` divides
  `N₁`. The proof is strong induction on the length of `rs`: while some entry
  divides the operator, divide by it and erase it (`List.prod_map_erase`).

## One test coprime to all remaining roots

`testDivisibleVectors a N` is the subspace of input vectors all of whose
tests are divisible by `a`, and `testDivisibleFunctionals a f` the subspace of
linear tests of a vector family divisible by `a`.

`exists_test_not_dvd`: suppose that no factor of an entry of `qs` divides
`N`. Then one vector `v` and one functional `ℓ` give a scalar polynomial
`p = ℓ (N · v)` that none of these factors divides. Minimality makes each
subspace of vectors proper. A vector space over the infinite field `ℂ` is not
a finite union of proper subspaces
(`Submodule.exists_forall_notMem_of_forall_ne_top`), which gives `v`. The same
fact for the subspaces of functionals gives `ℓ`.

## The squared product divides the numerator

`sq_dvd_of_minimal_bound`: let `qs` consist of simple roots none of which
divides the polynomial operator `N₁`. Suppose that for every `v`, on a dense
set of unitary parameters,
`|n(z)| ‖N₁(z) v‖² ≤ C_v |Q(z)² e(z)|` with `Q = ∏ qs` and regular `n`, `e`.
Then `Q² ∣ n`.

Proof. Take the test `p` of the previous section and its norm bound
`|p(z)| ≤ C_ℓ ‖N₁(z) v‖` (`IsPolynomialOn.exists_linear_test_norm_bound`).
Then `|n p²| ≤ C |Q² e|` on the dense set. The list cancellation theorem
`exists_polynomial_operator_quotient_of_unitary_pole_list`, applied to `n p²`
as an operator on `ℂ` and to the list `qs ++ qs`, gives `n p² = Q² g` with
`g` regular. A prime dividing `Q²` divides some root of `qs`, so it is
associated to it (`Prime.associated_of_dvd`). Hence it does not divide `p`.
`UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors` then gives
`Q² ∣ n`.

## Clearing the first family

`exists_unitaryPoleClearing_of_normIdentity`: let `N / b` be a rational
operator family with values in a normed space. `N` is polynomial and `b` has a
`RationalUnitaryPoleFactorization` with remainder `U`. Let `n`, `d` be regular,
`c ≥ 0`, and `σ ≥ 0` a function on the inputs. Assume that on a dense set of
unitary parameters `b(z) ≠ 0` and

```text
|n(z)| ‖N(z) v‖² = c |d(z)| |b(z)|² σ(v).
```

Then there are a list `qs` of poles and a polynomial operator `N₁` with
`U • Q • N = b • N₁`, where `Q = ∏ qs`, and `Q² ∣ n`. So `Q · (N / b)` equals
`N₁ / U` wherever `b ≠ 0`, and `U` has no unitary zeros.

The proof splits the poles of `b` into simple roots and applies
`exists_minimal_poleQuotient`. On the dense set the remaining factor `∏ ts` is
nonzero. Dividing the identity by `|∏ ts|²` gives
`|n| ‖N₁ v‖² = c σ(v) |Q² U² d|`, so `sq_dvd_of_minimal_bound` applies with
`e = U² d`.

In the application `n / d` is the density `µ` up to a constant, and the
identity is the norm identity of the intertwining operator. The conclusion
says that `Q` clears the unitary poles of the operator (the cleared quotient
`N₁ / U` is regular at every unitary parameter) and that `Q²` divides `n`, so
`µ / Q²` is regular at every unitary parameter, where `d` does not vanish.
This quotient may still vanish: the theorem asserts only the
square divisibility, not that the orders of `µ` and of the poles match. This
divisibility is the consequence for pole clearing of Waldspurger's comparison
of local orders on p. 312.

## Clearing a second family with the same density

`exists_unitaryPoleClearing_of_comparison`: let `Q` clear a first family as
above, `U • Q • N = b • N₁`, with `U` free of unitary zeros. Assume the first
identity holds at one vector `v₀` with `σ(v₀) > 0` and `c > 0`. Let a second
polynomial family `N' / b'`, with a pole factorization of `b'` and remainder
`U'`, satisfy on the same dense set

```text
|n(z)| ‖N'(z) w‖² = c' |d(z)| |b'(z)|² σ'(w),
```

with `d` free of unitary zeros. Then `U' • Q • N' = b' • N₂` for a polynomial
operator `N₂`. So the same product `Q` clears the unitary pole factors of
`b'`: `Q · (N' / b') = N₂ / U'` is regular wherever `U'` is nonzero, in
particular at every unitary parameter. At zeros of `U'` the theorem says
nothing; further cancellation in `N₂ / U'` may still give regularity there.

Proof. On the dense set `n(z) ≠ 0`, because the first identity has a positive
right side. The private lemma `rootProduct_sq_mul_eq` eliminates `n`, `d` and
the first family from the two identities and the clearing identity:

```text
(|Q(z)| ‖N'(z) w‖)² · c σ(v₀) |U(z)|² = c' σ'(w) |b'(z)|² ‖N₁(z) v₀‖².
```

The unitary group is compact through the canonical circle coordinates
`rationalCanonicalUnitaryUnramifiedCharacterCoordinates`. So `‖N₁(·) v₀‖` is
bounded by some `M`, and `|U|` has a positive minimum `m`. Hence
`|Q(z)| ‖N'(z) w‖ ≤ K_w |b'(z)|` with
`K_w = √(c' σ'(w) / (c σ(v₀))) · M / m`. This bound extends to all unitary
parameters (`hasClearedUnitaryBound_of_dense`). The list cancellation theorem
then divides `Q • N'` by the unitary pole product of `b'`, which gives `N₂`
with `U' • Q • N' = b' • N₂`.

In the application (`DynamicCommonLeviPairPoleClearing`) the second family is
the reverse integral, from `P(ψ')` back to `P(ψ)`, on the same inducing object
at the same unitary parameter. Its norm identity involves the same density.
The passage from the inducing object to its smooth dual at the inverse
parameter is a separate step, the transpose lemma of
`DynamicCommonLeviPairTransposeClearing`.
