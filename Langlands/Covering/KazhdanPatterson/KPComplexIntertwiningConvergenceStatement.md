# Convergence and holomorphy of the intertwining integrals of `GL_r(ℂ)`

Lean module: `Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergenceStatement`.
Namespace: `Langlands.KazhdanPatterson`.

This module states, for the smooth principal series of `GL_r(ℂ)`, the first assertion of
Proposition I.6.1 of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
printed p. 102): the intertwining integral `I_w` converges on its region and is analytic there. Its
only import is the module `KPComplexJacquetFunctionalEquationStatement`, whose definitions it uses.
The module states the result and does not prove it.

## Setting

As in `KPComplexJacquetFunctionalEquationStatement`:

* `principalSeries ℂ r (kpComplexCharacterFamily k s)` is the smooth principal series of
  `GL_r(ℂ)` for the characters `χᵢ(z) = (z/|z|)^{kᵢ} |z|_ℂ^{sᵢ}`, `k ∈ ℤ^r`, `s ∈ ℂ^r`,
  normalized by `δ^{1/2}` for the upper triangular Borel subgroup;
* for the permutation matrix `w = GeneralLinear.permutation r ℂ σ`, which sends the basis vector
  `e_j` to `e_{σ j}`, `kpComplexIntertwiningIntegral σ f g = ∫ f(w⁻¹ n(x) g) dx`, where `n(x)` is
  the upper unipotent matrix with entries `x` at the positions `InversionRoot σ` (the `(i, j)`
  with `i < j` and `σ⁻¹ j < σ⁻¹ i`, the root positions of `N*(w) = N ∩ w N⁻ w⁻¹`), the other
  off-diagonal entries being `0`, and `dx` is `kpComplexCoordinateMeasure (InversionRoot σ)`, the
  product of the measures `|dz ∧ dz̄|` (twice Lebesgue measure) in these entries;
* `kpComplexIntertwiningRegion σ` is the set of `s ∈ ℂ^r` with `Re(sᵢ - sⱼ) > 0` whenever `i < j`
  and `σ j < σ i`;
* `IsKPComplexFlatFamily k F`: `F s` lies in the principal series of `(k, s)` for every `s`, and
  its restriction to `U(r)` does not depend on `s`.

## The statement

`KPComplexIntertwiningConvergenceStatement` asserts, for every `r`, every `k : Fin r → ℤ` and every
permutation `σ` of `Fin r`:

1. for every `s ∈ kpComplexIntertwiningRegion σ` and every `f` in the principal series of
   `(k, s)`:
   * for every `g ∈ GL_r(ℂ)`, the function `x ↦ f(w⁻¹ n(x) g)` is integrable for
     `kpComplexCoordinateMeasure (InversionRoot σ)`;
   * `kpComplexIntertwiningIntegral σ f` lies in the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
2. for every flat family `F` for `k` and every `g`, the function
   `s ↦ kpComplexIntertwiningIntegral σ (F s) g` is complex differentiable (`DifferentiableOn ℂ`)
   on `kpComplexIntertwiningRegion σ`.

Part 1 holds for every smooth function of the principal series, not only for the members of flat
families. Taking `f = F s`, part 1 gives the third assertion of
`KPComplexJacquetFunctionalEquationStatement`. For `σ = Fin.revPerm` the region is
`kpComplexDominantRegion r` and the inversion positions are all the `(i, j)` with `i < j`; since the
integrand of the Jacquet integral `kpComplexCoordinateJacquetIntegrand f` is `x ↦ f(w₀⁻¹ n(x))`
times a continuous function of absolute value one, part 1 with `g = 1` gives its integrability at
every dominant `s`, the first assertion of `KPComplexJacquetFunctionalEquationStatement`.

## Comparison with the source

Kazhdan and Patterson state Proposition I.6.1 for their genuine principal series of the
`n`-fold cover over a local field; over `ℂ` the cover splits and these are the principal series
above (§I.6, printed pp. 100–101). On printed p. 101 they define `I_w : V(ω') → V(wω')` by
`(I_w f)(g) = ∫_{N*(w)} f(w⁻¹ n g) dn`, "which, as we shall see below, converges when `ω` is
dominant"; the membership of `I_w f` in the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)` is this
assertion `I_w f ∈ V(wω')`, with `(wχ)(a) = χ(w⁻¹ a w)` for diagonal `a`. Their convergence
condition `⟨α, σ(ω)⟩ > 0` for `α > 0`, `wα < 0` is `Re(sᵢ - sⱼ) > 0` for the roots `α = (i, j)`
with `i < j`, `σ j < σ i`.

Their analyticity assertion is that "the function `t ↦ I_w f_t` is analytic in the corresponding
region", for the sections `f_t = Ω_t f` defined in §I.2 (printed p. 62), where `Ω_t(nhk)` depends
only on the torus component `h` of the Iwasawa decomposition: the restriction of `f_t` to the
maximal compact subgroup is fixed and the parameter `t` varies. Here these sections are the flat
families `F`, with the parameter `s` in place of `t`, and part 2 states the analyticity of the
intertwined section `s ↦ I_w (F s)` by evaluating it at each point `g`: `s ↦ (I_w (F s))(g)` is
holomorphic on the region for every `g`. The second assertion of Proposition I.6.1 (holomorphy of
`I_w (f_t)` after division by the product of `L`-factors) is not part of this statement.

## The expected proof

By the Iwasawa decomposition, `|f(w⁻¹ n g)| ≤ sup_{U(r)} |f| · φ(w⁻¹ n g)`, where `φ` is the
`U(r)`-invariant member of the principal series with `k = 0` and the real parameter `Re s`,
normalized by `φ = 1` on `U(r)`. The integral of `φ` over `N*(w)` factors along a reduced
decomposition of `w` into the rank-one integrals `∫_ℂ (1 + |x|²)^{-(1 + Re(sᵢ - sⱼ))} dx`
(Gindikin–Karpelevich), which converge on the region.

The transformation law of `I_w f` under the diagonal torus follows from that of `f` and the change
of variables `n ↦ a n a⁻¹` on `N*(w)`, whose Jacobian combines with `δ^{1/2}(w⁻¹ a w)` to give
`δ^{1/2}(a)`. For the left invariance under the upper unipotent group `N`, put
`N⁺(w) = N ∩ w N w⁻¹`; every `n ∈ N` factors uniquely as `n = n⁺ n*` with `n⁺ ∈ N⁺(w)` and
`n* ∈ N*(w)`, and `f(w⁻¹ n⁺ n* g) = f(w⁻¹ n* g)` because `w⁻¹ n⁺ w ∈ N` and `f` is left
`N`-invariant. So `n ↦ f(w⁻¹ n g)` is a function on `N⁺(w) \ N`, the integral over `N*(w)` is its
integral for the right `N`-invariant measure on this quotient, with `N*(w)` as the set of
representatives, and the right translation `n ↦ n n₀` by `n₀ ∈ N` gives
`(I_w f)(n₀ g) = (I_w f)(g)`. (Translating the variable of `N*(w)` itself on the right by `n₀`
leaves `N*(w)` in general.) Smoothness in `g` and holomorphy in `s` follow by differentiation
under the integral sign, with locally uniform majorants of the same form.
Kazhdan and Patterson do not give the proof in detail; they note that it reduces to the case of a
simple reflection (printed p. 102).

## Sources

* D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984): §I.2, the
  sections `f_t`, printed p. 62; §I.6, the definition of `I_w`, printed p. 101, and
  Proposition I.6.1, printed p. 102.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
