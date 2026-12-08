# Theorem I.6.6 of Kazhdan–Patterson over ℂ from three subsidiary statements

Lean module: `Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationReductionStatement`.
Namespace: `Langlands.KazhdanPatterson`.

The module imports exactly the three modules `KPComplexIntertwiningConvergenceStatement`,
`KPComplexJacquetEntireContinuationStatement` and
`KPComplexSimpleJacquetFunctionalEquationStatement` of `Langlands.Covering.KazhdanPatterson`.
Each of them imports `KPComplexJacquetFunctionalEquationStatement`, whose definitions all four
propositions below use. The module defines one proposition and proves nothing.

## The statement

`KPComplexJacquetFunctionalEquationReductionStatement` is the proposition

\[
A \to B \to C \to T,
\]

equivalently \((A \wedge B \wedge C) \to T\). The four propositions are as follows. Throughout,
`w` is the permutation matrix `GeneralLinear.permutation r ℂ σ` of a permutation `σ` of `Fin r`,
`n(x)` is the unipotent matrix with coordinates `x` given by `inversionCoordinates σ`, the
principal series of `(k, s)` is `principalSeries ℂ r (kpComplexCharacterFamily k s)` for
`k ∈ ℤ^r` and `s ∈ ℂ^r`, a flat family for `k` is an `F` with `IsKPComplexFlatFamily k F` (`F s`
lies in the principal series of `(k, s)` for every `s ∈ ℂ^r`, and the restriction of `F s` to
`U(r)` does not depend on `s`), and `J(f)` is `kpComplexCoordinateJacquetIntegral f`.

- \(T\) is `KPComplexJacquetFunctionalEquationStatement`: Theorem I.6.6 of Kazhdan and Patterson
  for the principal series of `GL_r(ℂ)`, with the convergence assertions it uses. For every `r`
  and every `k ∈ ℤ^r`:
  1. for every flat family `F` for `k` and every `s ∈ kpComplexDominantRegion r`, the Jacquet
     integrand `kpComplexCoordinateJacquetIntegrand (F s)` is integrable for the coordinate
     measure `kpComplexCoordinateMeasure` on the upper unipotent group;
  2. there is a `Λ` with `IsKPComplexJacquetContinuation k Λ`: `Λ s` is a complex-linear form on
     the functions `GL_r(ℂ) → ℂ` for every `s ∈ ℂ^r`, and for every flat family `F` for `k` there is
     a set `U` such that `s ↦ Λ s (F s)` is meromorphic on `ℂ^r` with domain of holomorphy `U` (in
     the sense of `Langlands.Analysis.Meromorphic.IsMeromorphicOn`: `U` is open and dense, the
     function is holomorphic on `U`, and every point of `ℂ^r` has a connected open neighbourhood
     `V` with holomorphic `g`, `h` on `V`, `g` not identically zero on `V`, and `g · f = h` on
     `U ∩ V`) and `Λ s (F s) = J(F s)` at every dominant `s ∈ U` (the values off `U` are not
     constrained);
  3. for every permutation `σ`, every flat family `F` for `k` and every
     `s ∈ kpComplexIntertwiningRegion σ`, the function `x ↦ F s (w⁻¹ n(x) g)` is integrable for
     `kpComplexCoordinateMeasure (InversionRoot σ)` for every `g`, and
     `kpComplexIntertwiningIntegral σ (F s)` lies in the principal series of
     `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
  4. for every permutation `σ`, all `Λ`, `Λ'` with `IsKPComplexJacquetContinuation k Λ` and
     `IsKPComplexJacquetContinuation (k ∘ σ⁻¹) Λ'`, and every flat family `F` for `k` whose
     member `F 0` is `U(r)`-finite (it lies in `kFiniteFunctions` of the principal series of
     `(k, 0)` for `unitaryCompact ℂ r`), there is a nonempty open set
     `W ⊆ kpComplexIntertwiningRegion σ` with
     `Λ' (s ∘ σ⁻¹) (kpComplexIntertwiningIntegral σ (F s)) = kpComplexJacquetFactor σ k s * Λ s (F s)`
     for all `s ∈ W`.
- \(A\) is `KPComplexIntertwiningConvergenceStatement`: for every `r`, every `k ∈ ℤ^r` and every
  permutation `σ`,
  1. for every `s ∈ kpComplexIntertwiningRegion σ` and every `f` in the principal series of
     `(k, s)`, the function `x ↦ f(w⁻¹ n(x) g)` is integrable for
     `kpComplexCoordinateMeasure (InversionRoot σ)` for every `g`, and
     `kpComplexIntertwiningIntegral σ f` lies in the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
  2. for every flat family `F` for `k` and every `g`, the function
     `s ↦ kpComplexIntertwiningIntegral σ (F s) g` is complex differentiable
     (`DifferentiableOn ℂ`) on `kpComplexIntertwiningRegion σ`.
- \(B\) is `KPComplexJacquetEntireContinuationStatement`: for every `r`, every `k ∈ ℤ^r` and
  every flat family `F` for `k`, there is a function `c : ℂ^r → ℂ`, complex differentiable on all
  of `ℂ^r` (`Differentiable ℂ c`), with `c s = J(F s)` for every
  `s ∈ kpComplexDominantRegion r`. Here `J` is a Bochner integral; \(B\) concerns its values and
  asserts no convergence.
- \(C\) is `KPComplexSimpleJacquetFunctionalEquationStatement`. Here `Λ` is a family that assigns
  to every `s ∈ ℂ^r` a complex-linear form `Λ s` on the space of all functions `GL_r(ℂ) → ℂ`
  (`Λ : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ`), as in part 2 of \(T\). Call such
  a `Λ` an entire continuation for `k`, `IsKPComplexEntireJacquetContinuation k Λ`, when for every
  flat family `F` for `k` the function `s ↦ Λ s (F s)` is complex differentiable on all of `ℂ^r`
  and equals `J(F s)` at every `s ∈ kpComplexDominantRegion r`. Linearity of each `Λ s` is part of
  the type of `Λ`; the two conditions on the values along flat families do not imply it. Then \(C\)
  asserts: for every `r`, every `k ∈ ℤ^r` and all `i j : Fin r` with `(j : ℕ) = i + 1`, putting
  `τ = Equiv.swap i j`, for every entire continuation `Λ` for `k`, every entire continuation `Λ'`
  for `k ∘ τ⁻¹` (both families of complex-linear forms of the same type) and every flat family `F`
  for `k`
  whose member `F 0` is `U(r)`-finite (as in part 4 of \(T\)), there is a nonempty open set
  `W ⊆ kpComplexIntertwiningRegion τ` with
  `Λ' (s ∘ τ⁻¹) (kpComplexIntertwiningIntegral τ (F s)) = kpComplexJacquetFactor τ k s * Λ s (F s)`
  for all `s ∈ W`.

The proposition asserts the implication only. It asserts none of \(A\), \(B\), \(C\) and \(T\).

## Provenance

This is a derived statement. Kazhdan and Patterson do not state it. It records how Theorem I.6.6
over \(\mathbb C\) is assembled from three ingredients, following the structure of their §I.6.
Over \(\mathbb C\) the cover splits and their genuine principal series are those of
`GL_r(ℂ)` (printed pp. 100–101).

- **Convergence, parts 1 and 3 of \(T\).** Proposition I.6.1 (printed p. 102) asserts that the
  integral defining `I_w` converges when `⟨α, σ(ω)⟩ > 0` for all `α > 0` with `wα < 0`, and that
  `t ↦ I_w f_t` is analytic in that region. \(A\) states this convergence for every vector of the
  principal series, with the membership of `I_w f` in the principal series of `wω` that the
  definition `I_w : V(ω') → V(wω')` on printed p. 101 presupposes, and the analyticity on flat
  families evaluated at each `g`. Part 3 of \(T\) is part 1 of \(A\) for the members `F s` of flat
  families. For the longest permutation `w₀ = Fin.revPerm`, the region
  `kpComplexIntertwiningRegion w₀` is `kpComplexDominantRegion r`, and the Jacquet integrand is the
  integrand of the intertwining integral of `w₀` at `g = 1` multiplied by a continuous function
  of absolute value one. So part 1 of \(T\), the convergence of the Jacquet integral for dominant
  parameters (printed p. 104), is also of the kind of Proposition I.6.1.
- **Continuation, part 2 of \(T\).** Before Theorem I.6.6 (printed p. 105) Kazhdan and Patterson
  state that `t ↦ ⟨λ, f_t⟩` has a meromorphic extension, so that the Jacquet functional `λ` can be
  defined on a generic `V(ω')`. They present this, with the theorem, as a reformulation of known
  results of H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley* (1967), their
  reference [22]. \(B\) asks for this continuation one flat family at a time, and asks for an
  entire continuation. Part 2 of \(T\) asks for a single family of linear forms `Λ` whose values
  on every flat family are meromorphic continuations.
- **Functional equation, part 4 of \(T\).** On printed p. 101 Kazhdan and Patterson note that the
  analogue of Proposition I.2.3(a) holds, so that, as in §I.2, most problems about the
  intertwining operators `I_w` reduce to the case \(r = 2\). Proposition I.2.3(a) (printed
  pp. 62–63) says that `I_{w₁w₂} = I_{w₁} I_{w₂}` when \(\ell(w_1 w_2) = \ell(w_1) + \ell(w_2)\) and
  both integrals on the right converge absolutely. Along a reduced word of `σ` the intertwining
  integrals compose in this way, and `kpComplexJacquetFactor σ k s` is a product over the
  inversions of `σ`. On this route part 4 of \(T\) for a general `σ` rests on the case of a
  simple reflection, and \(C\) is the case `σ = τ = (i i+1)` of part 4, weaker in one respect:
  `Λ` and `Λ'` range only over entire continuations, not over all continuations in the sense of
  `IsKPComplexJacquetContinuation`. As in part 4, the identity is required only on some nonempty
  open subset of the region. The passage from \(C\) to part 4 also uses the identity theorem, to
  extend identities from such an open set to the connected region and to compare entire with
  meromorphic continuations.
  Kazhdan and Patterson give no proof of Theorem I.6.6. They call it a special case of the
  functional equation proved by Jacquet [22].

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770). Source
  `kazhdan-patterson-1984-metaplectic-forms`; PDF page = printed page − 33.
  - Printed pp. 62–63: Proposition I.2.3(a).
  - Printed p. 100: the three archimedean cases, two of them over \(\mathbb C\).
  - Printed p. 101: the splitting of the cover over \(\mathbb C\), `V(ω')`, the definition of
    `I_w`, and the analogue of Proposition I.2.3(a) with the reduction to \(r = 2\).
  - Printed p. 102: Proposition I.6.1 and the remark that its proof reduces to a simple
    reflection.
  - Printed p. 104: the Jacquet integral `λ_η` for dominant `ω`.
  - Printed p. 105: the meromorphic extension of `t ↦ ⟨λ, f_t⟩` and Theorem I.6.6.
- H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley*, Bull. Soc. Math.
  France 95 (1967), 243–309 (reference [22] of Kazhdan and Patterson).
