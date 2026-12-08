# The functional equation of the Jacquet integral of `GL_r(ℂ)` for a simple reflection

Lean module: `Langlands.Covering.KazhdanPatterson.KPComplexSimpleJacquetFunctionalEquationStatement`.
Namespace: `Langlands.KazhdanPatterson`.

This module states the case of a simple reflection of Theorem I.6.6 of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed p. 105) over `ℂ`, for entire
continuations of the Jacquet integral, in the conventions of the module
`KPComplexJacquetFunctionalEquationStatement`, its only import, whose definitions it uses. The
module states the result and does not prove it.

## Setting

As in `KPComplexJacquetFunctionalEquationStatement`: `principalSeries ℂ r
(kpComplexCharacterFamily k s)` is the smooth principal series of `GL_r(ℂ)` for the characters
`χᵢ(z) = (z/|z|)^{kᵢ} |z|_ℂ^{sᵢ}`; `IsKPComplexFlatFamily k F` says that `F s` lies in the
principal series of `(k, s)` for every `s ∈ ℂ^r` with a restriction to `U(r)` independent of `s`;
`kpComplexCoordinateJacquetIntegral` is the Jacquet integral `∫_N ē(n) f(w₀⁻¹ n) dn` and
`kpComplexDominantRegion r` the set of `s` with `Re(sᵢ - sⱼ) > 0` for all `i < j`;
`kpComplexIntertwiningIntegral σ f g = ∫ f(w⁻¹ n(x) g) dx` for the permutation matrix `w` of `σ`;
`kpComplexIntertwiningRegion σ` is the set of `s` with `Re(sᵢ - sⱼ) > 0` for `i < j`,
`σ j < σ i`; and `kpComplexJacquetFactor σ k s` is the product over these `(i, j)` of
`(-1)^{kᵢ} ε(kᵢ - kⱼ)⁻¹ L(kᵢ - kⱼ, sᵢ - sⱼ) / L(kⱼ - kᵢ, 1 - (sᵢ - sⱼ))`, where
`L(d, a) = kpComplexLFactor d a` and `ε(d) = kpComplexEpsilonFactor d` are Kazhdan and Patterson's
`L(χ)` (printed p. 101) and `ε(χ)` (printed p. 105) of `χ = (z/|z|)^d |z|_ℂ^a`.

## The definition

`IsKPComplexEntireJacquetContinuation k Λ`, for `Λ : (Fin r → ℂ) → (GL_r(ℂ) → ℂ) →ₗ[ℂ] ℂ`: for
every flat family `F` for `k`,

* `s ↦ Λ s (F s)` is complex differentiable on all of `ℂ^r` (`Differentiable ℂ`), and
* `Λ s (F s) = kpComplexCoordinateJacquetIntegral (F s)` for every `s ∈ kpComplexDominantRegion r`.

It is the notion `IsKPComplexJacquetContinuation` of `KPComplexJacquetFunctionalEquationStatement`
with the whole space `ℂ^r` as domain of holomorphy: with `U = ℂ^r`, the condition
`Langlands.Analysis.Meromorphic.IsMeromorphicOn` of that notion holds exactly when the function is
holomorphic on `ℂ^r` (take `W = ℂ^r`, `g = 1`), so an entire continuation is a continuation in the
sense of `IsKPComplexJacquetContinuation`. Since the dominant region is open and nonempty,
`s ↦ Λ s (F s)` is determined by the Jacquet integral (identity theorem); `Λ s` itself is
constrained only on the members at `s` of flat families.

## The statement

`KPComplexSimpleJacquetFunctionalEquationStatement` asserts: for every `r`, every
`k : Fin r → ℤ` and all `i j : Fin r` with `(j : ℕ) = i + 1`, put `σ = Equiv.swap i j`. For all
`Λ` with `IsKPComplexEntireJacquetContinuation k Λ` and `Λ'` with
`IsKPComplexEntireJacquetContinuation (k ∘ σ⁻¹) Λ'`, and every flat family `F` for `k` whose member
`F 0` is `U(r)`-finite (`kFiniteFunctions` of the principal series of `(k, 0)` for
`unitaryCompact ℂ r`), there is an open nonempty `W ⊆ kpComplexIntertwiningRegion σ` with

`Λ' (s ∘ σ⁻¹) (kpComplexIntertwiningIntegral σ (F s)) = kpComplexJacquetFactor σ k s * Λ s (F s)`

for all `s ∈ W`.

For `σ = (i i+1)` the region is the half-space `Re(sᵢ - sᵢ₊₁) > 0`, and the factor has the single
root `(i, i + 1)`:
`kpComplexJacquetFactor σ k s = (-1)^{kᵢ} ε(kᵢ - kᵢ₊₁)⁻¹ L(kᵢ - kᵢ₊₁, sᵢ - sᵢ₊₁) /
L(kᵢ₊₁ - kᵢ, 1 - (sᵢ - sᵢ₊₁))`. For `s` in the region, `s ∘ σ⁻¹` exchanges `sᵢ` and `sᵢ₊₁` and is
not dominant, so the left side is a value of the continuation `Λ'` outside the region of
convergence of the Jacquet integral.

## Scope of the conclusion

The statement is the fourth assertion of `KPComplexJacquetFunctionalEquationStatement` for
`σ = (i i+1)`, weakened in one respect: the continuations `Λ` and `Λ'` range only over entire
continuations (`IsKPComplexEntireJacquetContinuation`), not over all meromorphic ones. As in that
assertion, the identity is required only on some nonempty open subset `W` of the region, not on
the whole region. Kazhdan and Patterson state Theorem I.6.6 as an identity of Whittaker
functionals at generic parameters, after meromorphic continuation. The two restrictions leave out
only what the expected derivation of the general case adds by the identity theorem:

* For a `U(r)`-finite flat family both sides are expected to be holomorphic in `s` on the region,
  which is connected, so an identity on a nonempty open subset extends to the whole region by the
  identity theorem.
* A meromorphic continuation of the Jacquet integral in a flat family agrees with the entire one
  where both are holomorphic, again by the identity theorem, since both equal the Jacquet integral
  on the dominant points of their domains.

## Use

The expected reduction of the general case of Theorem I.6.6 to this one writes a permutation as a
product of simple reflections along a reduced word. When the lengths of `σ₁` and `σ₂` add, the
inversion set of `σ₁σ₂` is the disjoint union of that of `σ₂` and the transport by `σ₂⁻¹` of that
of `σ₁` (`Langlands.GeneralLinear.permutationInversions_mul_of_length_additive`), so that

`kpComplexJacquetFactor (σ₁ * σ₂) k s =
  kpComplexJacquetFactor σ₂ k s * kpComplexJacquetFactor σ₁ (k ∘ σ₂⁻¹) (s ∘ σ₂⁻¹)`;

and the map `(a₂, a₁) ↦ w₁ a₂ w₁⁻¹ a₁` from `N*(w₂) × N*(w₁)` to `N*(w₁w₂)` carries the product of
the coordinate measures to the coordinate measure
(`Langlands.GeneralLinear.inversionProduct_measurePreserving`), so that, where the integrals
converge absolutely, the intertwining integral of `σ₁ * σ₂` is the intertwining integral of `σ₁`
applied to that of `σ₂`. This is the analogue over archimedean fields of Proposition I.2.3(a),
which Kazhdan and Patterson note on printed p. 101.

## The expected proof

Write the Jacquet integral of `GL_r` as the Jacquet integral of the Levi subgroup of type
`(1, …, 2, …, 1)` (with the block `{i, i + 1}`) applied to an integral over its unipotent radical.
This reduces the identity to `GL_2(ℂ)`, where it can be computed on the functions of each
`U(2)`-type or derived from J. Tate's local functional equation (*Number theoretic background*,
1979, (3.2.1), printed p. 13) for the character `χᵢ/χᵢ₊₁`. The constant of that functional
equation for `ψ = e` and `dx = |dz ∧ dz̄|` is `ε(z^{-N}|z|_ℂ^s, e, dx) = i^N` (Tate (3.2.5), printed
p. 13), the inverse of Kazhdan and Patterson's `ε(χ) = i^{-m}`; this is the factor `ε⁻¹` of
`kpComplexJacquetFactor`. The continuation `Λ'` is identified, on a connected open set of
parameters containing dominant ones, with the iterated integral whose inner integral is the
continued `GL_2` Jacquet integral.

## Sources

* D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.6:
  `L(χ)`, printed p. 101; `ε(χ)`, `e` and Theorem I.6.6, printed p. 105.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
  They present the theorem as a reformulation of known results, with only a remark on its proof
  (by the global functional equation and a reduction to `r = 2`), and cite H. Jacquet, *Fonctions
  de Whittaker associées aux groupes de Chevalley*, Bull. Soc. Math. France 95 (1967), 243–309,
  and F. Shahidi, Compositio Math. 37 (1978), 171–207, and Duke Math. J. 47 (1980), 99–125.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, part 2 (1979), 3–26: (3.2.1) and (3.2.5), printed
  p. 13.
