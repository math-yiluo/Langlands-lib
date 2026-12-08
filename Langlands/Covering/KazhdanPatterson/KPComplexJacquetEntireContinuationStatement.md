# Entire continuation of the Jacquet integral of a flat family of `GL_r(ℂ)`

Lean module: `Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationStatement`.
Namespace: `Langlands.KazhdanPatterson`.

This module states Jacquet's continuation theorem for the principal series of `GL_r(ℂ)`, one flat
family at a time, in the conventions of the module `KPComplexJacquetFunctionalEquationStatement`,
its only import, whose definitions it uses. The module states the result and does not prove it.

## Setting

* `principalSeries ℂ r (kpComplexCharacterFamily k s)` is the smooth principal series of
  `GL_r(ℂ)` for the characters `χᵢ(z) = (z/|z|)^{kᵢ} |z|_ℂ^{sᵢ}`, `k ∈ ℤ^r`, `s ∈ ℂ^r`, induced
  from the upper triangular Borel subgroup with the normalization `δ^{1/2}`.
* `IsKPComplexFlatFamily k F`: `F s` lies in the principal series of `(k, s)` for every
  `s ∈ ℂ^r`, and the restriction of `F s` to `U(r)` does not depend on `s`. The family need not be
  `U(r)`-finite.
* `kpComplexCoordinateJacquetIntegral f = ∫ ē(∑ᵢ x_{i,i+1}) f(w₀⁻¹ n(x)) dx` is the Jacquet
  integral, in the coordinates `x` of the upper unipotent group with the product of the measures
  `|dz ∧ dz̄|`, `e(z) = exp(2πi(z + z̄))` and `w₀` the permutation matrix of `Fin.revPerm`. It is
  a Bochner integral, so it is `0` where the integrand is not integrable.
* `kpComplexDominantRegion r` is the set of `s` with `Re(sᵢ - sⱼ) > 0` for all `i < j`. For
  dominant parameters Kazhdan and Patterson define the Whittaker functional `λ` by this integral
  (§I.6, printed p. 104).

## The statement

`KPComplexJacquetEntireContinuationStatement` asserts: for every `r`, every `k : Fin r → ℤ` and
every flat family `F` for `k`, there is a function `c : (Fin r → ℂ) → ℂ` that is complex
differentiable on all of `ℂ^r` (`Differentiable ℂ c`) with
`c s = kpComplexCoordinateJacquetIntegral (F s)` for every `s ∈ kpComplexDominantRegion r`.

Since the dominant region is a nonempty open set and `ℂ^r` is connected, such a `c` is unique
(identity theorem). The statement asserts more than the second assertion of
`KPComplexJacquetFunctionalEquationStatement`, which asks only for a meromorphic continuation:
here the continuation of each family is entire. On the other hand it gives no linear form: the
continuation is asserted family by family, and its linearity in `F` is not part of this statement.

## Sources and provenance

Kazhdan and Patterson define the Jacquet integral `⟨λ, f⟩ = ∫_{N} ē(n) f(w₀⁻¹ n) dn` for dominant
parameters (§I.6, printed p. 104) and state, before Theorem I.6.6 (printed p. 105), that
`t ↦ ⟨λ, f_t⟩` has a meromorphic extension to the whole parameter space, as part of known results
that they reformulate: the functional equation of H. Jacquet, *Fonctions de Whittaker associées
aux groupes de Chevalley*, Bull. Soc. Math. France 95 (1967), 243–309 (see also F. Shahidi,
Compositio Math. 37 (1978) and Duke Math. J. 47 (1980)).

The entire continuation stated here is used by H. Jacquet, *Archimedean Rankin–Selberg
integrals* (2009), for `GL_n` over `ℝ` and `ℂ` (page numbers of the author-posted version):

* §7.2 (p. 47): the linear form `λ_u(f) = ∫_{N_n} f(v) θ̄_{ψ,n}(v) dv` (the complex conjugate of
  `θ_{ψ,n}`), defined by a convergent integral
  for `Re u₁ < Re u₂ < … < Re u_n`, "extends by analytic continuation into a linear form `λ_u` …
  which is defined for all `u` and never `0`", citing N. Wallach, *Real Reductive Groups II*,
  Theorem 15.4.1;
* §3.3 (p. 17): the space `I_μ` of the induced representations of the family is the space of
  their restrictions to the maximal compact subgroup, independent of `u`, and the linear form can
  be chosen so that `(u, f) ↦ λ_u(f)` is continuous and, for each `f ∈ I_μ`, `u ↦ λ_u(f)` is
  holomorphic (Wallach, Theorem 15.4.1).

A vector of `I_μ`, a function on the maximal compact subgroup, is exactly a flat family, so these
give the statement here. Jacquet induces from the lower triangular Borel subgroup and integrates
over the upper unipotent group without a Weyl element. The map `f ↦ f(w₀⁻¹ ·)` carries the
principal series above to his induced representation with the reversed data: since conjugation by
`w₀` reverses the diagonal, numbering the indices `1, …, r`, his parameter and normalized
characters are `uᵢ = s_{r+1−i}` and `μᵢ(z) = (z/|z|)^{k_{r+1−i}}`. Both models use
`|z|_ℂ = |z|²`, so each exponent keeps its scale, and the same conjugation turns the modulus `δ`
of the upper Borel subgroup, which normalizes the principal series above, into the modulus of the
lower one, his normalization `δ_n^{-1/2}`. The reversal carries the dominant region
`Re s₁ > ⋯ > Re s_r` to his region of convergence (7.3), `Re u₁ < ⋯ < Re u_r`. The map also
carries flat families to his compact-picture vectors, which do not depend on `u`, and the integral
`kpComplexCoordinateJacquetIntegral` to his `λ_u` for the character `ψ = e`: by (2.2), p. 3,
`θ_{ψ,n}(v) = ψ(∑ᵢ v_{i,i+1})`, so his integrand factor `θ̄_{ψ,n}(v) = ē(∑ᵢ v_{i,i+1})` is the
character factor of `kpComplexCoordinateJacquetIntegral`. The identification holds up to the
normalization of the Haar measure on `N_n`, a positive constant that does not depend on the
parameter. Precomposing his holomorphic function `u ↦ λ_u(f)` with the reversal of coordinates
`uᵢ = s_{r+1−i}` and multiplying by that constant gives the entire function of `s` in the
statement.

* D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.6,
  printed pp. 104–105. [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
* H. Jacquet, *Archimedean Rankin–Selberg integrals*, in *Automorphic Forms and L-functions II:
  Local Aspects*, Contemp. Math. 489, Amer. Math. Soc., 2009, 57–172; §3.3 (p. 17) and §7.2
  (p. 47) of the author-posted version.
* N. R. Wallach, *Real Reductive Groups II*, Academic Press, 1992, Theorem 15.4.1 (cited through
  Jacquet).
