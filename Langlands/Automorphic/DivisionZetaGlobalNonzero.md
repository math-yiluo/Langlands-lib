# A nonzero analytic value of a global direct zeta continuation

The Lemma of Deligne, Kazhdan and Vignéras, *Représentations des
algèbres centrales simples p-adiques* (1984), B.1.e, printed pp. 80–81,
divides two global functional equations written with partial
`L`-functions and `ε`-factors. Godement and Jacquet, *Zeta Functions of
Simple Algebras*, LNM 260 (1972), proof of Corollary 13.8, printed
pp. 180–181, build global zeta integrals from products of local tests and
coefficients and sum them in (13.8.1). A comparison written with
individual global zeta integrals divides by one of them, so it needs a
point where that integral is nonzero. This derived criterion gives such
a point when the integrand splits into an archimedean and a finite
factor. Here `A` is a central simple algebra
over the number field `F`,
`G = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`, `G∞` and `Gf`
are the archimedean and finite adelic groups of points of `G`, and
`pair F G x y` is the adelic point with components `x ∈ G∞` and
`y ∈ Gf`.

## Statement

`divisionZetaGlobalNonzero` takes a function `Φ` on the adelic algebra,
a function `f` on the adelic points and a meromorphic continuation `Z` of
their global zeta integral, in the sense of `IsZetaContinuation`. Assume
there are functions `a` on `G∞` and `b` on `Gf` with:

- `a` continuous, `Re a(x) ≥ 0` for all `x` and `Re a(1) > 0`;
- `b` measurable, and `|Nrd(y)| ≤ 1` whenever `b(y) ≠ 0`, where
  `|Nrd|` is `reducedNormAbs F A`;
- `Φ(pair x y) · f(pair x y) = a(x) · b(y)` for all `x`, `y`, where `Φ`
  is evaluated at the adelic unit corresponding to `pair x y`;
- a compact open subset `K` of `Gf` containing `1` such that `b`
  restricted to `{y : |Nrd(y)| = 1}` is the indicator function of `K`.

Then `Z` is analytic and nonzero at some point.

## Proof

`exists_productHaar` gives a Haar measure on `Gf` whose product with Haar
measure on `G∞` corresponds to Haar measure on the adelic points under
the splitting homeomorphism. The reduced-norm power is a character, so
the zeta integrand at `pair x y` is `a(x)|Nrd(x)|^s · b(y)|Nrd(y)|^s`.
For real `s > n`, with `n` the reduced degree, the product is integrable.
The archimedean factor is continuous and nonzero at `1`, so it is not
almost everywhere zero, and integrability of the product forces
integrability of the finite factor. Applied at one real parameter, this
lets `eventually_zetaWeight_integral_ne_zero` show that the finite
integral is nonzero for all large real `s`. Its limit is the positive
Haar measure of the nonempty compact open set `K`. Fix such a real
`t > n`. Then the finite factor is not almost everywhere zero, which gives
integrability of the archimedean factor. The real part of the archimedean
factor is nonnegative, continuous and positive at `1`, so its integral
has positive real part. By Fubini, `Z(t)` is the product of the two
nonzero integrals. `Z` is analytic at `t` because `t` lies in the
half-plane `Re s > n`.
