# The normalized spherical vector of an unramified principal series

Let `B` be Borel data `(M, U, P)` with compact open level `K = B.level` of a locally compact
nonarchimedean group `G` (`BorelData` in `SimilitudePrincipalSeries`).

## The Iwasawa condition

`BorelData.IsIwasawa B` has two fields:

* `exists_mul_mem`: every `g ∈ G` has some `k ∈ K` with `g k ∈ P`, that is, `G = P K`;
* `projection_mem`: the torus component `B.borel.projection p` of an element `p ∈ P ∩ K` lies
  in `K`.

## Functions on `P \ G / K`

Fix a character `ν` of `M` that is trivial on `M ∩ K`.

* `IsIwasawa.iwasawaFunction ν g` is `ν(proj p)` for the decomposition `g k = p` given by a
  chosen `k = iwasawaLevel g`. By `character_projection_eq`, two elements of `P` that differ by
  an element of `K` have the same value of `ν ∘ proj`, so the value does not depend on the
  choice: `iwasawaFunction_eq` gives `φ(p k) = ν(proj p)` for all `p ∈ P`, `k ∈ K`.
* `iwasawaFunction_mul_level`: `φ(g k) = φ(g)` for `k ∈ K`.
* `iwasawaFunction_mul_borel`: `φ(p g) = ν(proj p) φ(g)` for `p ∈ P`.
* `iwasawaFunction_one`: `φ(1) = 1`.
* `eq_iwasawaFunction`: a function `F : G → ℂ` with `F(p g) = ν(proj p) F(g)` and
  `F(g k) = F(g)` satisfies `F = F(1) φ`. The proof evaluates at `g = (g k) k⁻¹` with
  `k = iwasawaLevel g`.

## The spherical vector

For an unramified character `χ` (`B.UnramifiedCharacter`), `sphericalCharacter χ` is the
character `δ_B^{1/2} χ` of `M`, where `δ_B^{1/2} = B.borel.halfModulus` is the square root of
the Haar modulus of `M` acting on `U`. It is trivial on `M ∩ K`
(`sphericalCharacter_eq_one`): `χ` is unramified and the modulus is trivial on the compact
group `M ∩ K` (`HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen`).

`IsIwasawa.sphericalVector χ` is the element of the normalized principal series
`B.principalSeries χ` whose underlying function is `iwasawaFunction (sphericalCharacter χ)`,
built with `Character.smoothFunctionOf`; its covariance `f(u m g) = δ_B^{1/2}(m) χ(m) f(g)`
is `iwasawaFunction_mul_borel` applied to `p = u m`, and its smoothness is right
`K`-invariance. `eval_sphericalVector` states that evaluation returns this function, and
`eval_sphericalVector_mul_borel` gives `φ_K(p k) = δ_B^{1/2} χ(proj p)`.

`isStandardSphericalVector_sphericalVector`: `sphericalVector χ` is fixed by `K` and takes the
value `1` at the identity, which is `BorelData.IsStandardSphericalVector`.

This is the normalized spherical function `φ_K` of Casselman, *The unramified principal series
of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §3.
