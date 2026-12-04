# Proof of `CyclicInductionDiscreteSeriesTraceNonvanishingStatement`

Lean module: `Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing`. The module
proves

`theorem cyclicInductionDiscreteSeriesTraceNonvanishing :
  CyclicInductionDiscreteSeriesTraceNonvanishingStatement.{u, v, uW}`

with the universes `u` of `F`, `v` of `E` and `uW` of the space of `τ` independent. This is the
local assertion of Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), §8.12 (printed p. 178). Let `E/F` be a cyclic extension of
degree `d` of nonarchimedean local fields of characteristic zero with generator `σ₀`, `0 < m`,
`κ` a character of `Fˣ` with kernel the norm group, `b` a basis of `E` over `F`, and `e₀ ≠ 0` with
`σ₀ e₀ = (−1)^{m(d−1)} e₀`. Then for every irreducible square-integrable representation `τ` of
`GL_m(E)` and every Haar measure `μH` on `GL_m(E)` there is a Schwartz–Bruhat function `f` on
`GL_m(E)` such that

1. `f h ≠ 0` implies that `restrictionEmbedding b m h` is regular semisimple in `GL_{md}(F)`;
2. `IsKappaTransferCompatible b κ σ₀ e₀ μH f`;
3. `tr τ(f) ≠ 0`.

The page of `Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishingStatement`
states the proposition in detail. The proof does not use the continuity of `κ`.

## Construction

Write `ι = restrictionEmbedding b m`, and for `τ' ∈ Gal(E/F)` let `α τ'` be the entrywise action
of `τ'` on `GL_m(E)` as a topological group automorphism
(`TwistedVanDijk.entrywiseContinuousAut`). It preserves `μH`
(`TwistedVanDijk.map_entrywiseAut_eq`).

1. **Conjugate representations.** For each `τ'`, `ρ τ' = τ ∘ (α τ')⁻¹` is irreducible
   (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`) and square-integrable
   (`isSquareIntegrableModCenter_comp_continuousMulEquiv`, applied for every Haar measure on the
   central quotient).
2. **A test function near the elliptic set.** Let `U` be the set of `h ∈ GL_m(E)` that are
   regular elliptic and have `ι h` regular semisimple. It is open
   (`isOpen_regularElliptic_restrictionRegular`) and meets every neighbourhood of every regular
   elliptic element (`exists_mem_regularElliptic_restrictionRegular`). By
   `exists_supported_sum_distribution_ne_zero` (module
   `Langlands.BaseChange.DiscreteSeriesEllipticTraceSum`) for the family `ρ` indexed by the
   finite group `E ≃ₐ[F] E`, there is `f₀` supported in `U` with
   `∑ τ', tr ρ τ' (f₀) ≠ 0`.
3. **Galois average.** Let `f = ∑ τ', f₀ ∘ α τ'`, so `f h = ∑ τ', f₀(τ'(h))`.

## Verification

* **Support.** If `f h ≠ 0`, some `τ'(h)` lies in `U`. Then `ι(τ'(h)) = S (ι h) S⁻¹` with
  `S = restrictionGaloisUnit b τ' m` (`restrictionEmbedding_entrywiseAut`), so `ι h` is regular
  semisimple (`isRegularSemisimple_conj_iff`).
* **Transfer condition.** `f` is invariant under `σ₀`: `f(σ₀(h)) = ∑ τ', f₀((τ' σ₀)(h))`
  (`entrywiseAut_mul_apply`), and `τ' ↦ τ' σ₀` is a bijection of `E ≃ₐ[F] E`. If `f h ≠ 0`, some
  `τ'(h)` is regular elliptic, so the characteristic polynomial of `τ'(h)`, and hence that of
  `h`, is irreducible over `E` (`irreducible_charpoly_entrywiseAut_iff`). The theorem
  `isKappaTransferCompatible_of_entrywiseAut` (module
  `Langlands.BaseChange.CyclicInductionGaloisCompatibility`) then gives
  `IsKappaTransferCompatible b κ σ₀ e₀ μH f`.
* **Trace.** By linearity and change of variables along the measure-preserving automorphism
  `(α τ')⁻¹` (`Character.distribution_comp_automorphism`),
  `tr τ(f) = ∑ τ', tr τ(f₀ ∘ α τ') = ∑ τ', tr ρ τ' (f₀) ≠ 0`.

## Comparison with the source

Henniart–Herb take the characteristic function of a union of pairwise disjoint Galois translates
of a small neighbourhood of a suitable regular elliptic element. They find that element from the
linear independence of the characters `Θ_τ ∘ g` on the elliptic set. The Lean proof uses an
arbitrary Galois-invariant test function supported where the characteristic polynomial is
irreducible. It proves the transfer condition for every such function, including the
normalisation of the measures and of the factor `κ(det x)`
(`isKappaTransferCompatible_of_entrywiseAut`). The needed nonvanishing comes from a
pseudo-coefficient with central translates and elliptic trace determination
(`exists_ellipticSupported_sum_distribution_ne_zero`), not from orthogonality of elliptic
characters.

## Modules

* `Langlands.BaseChange.CyclicInductionGaloisConjugacy`: Galois conjugacy versus conjugacy in
  `GL_{md}(F)`, the matrix of the Galois action, and the transfer factor under Galois
  conjugation.
* `Langlands.BaseChange.CyclicInductionGaloisCompatibility`: the transfer condition for
  Galois-invariant functions.
* `Langlands.BaseChange.CyclicInductionRegularDensity`: openness and density of the elliptic
  elements regular in `GL_{md}(F)`.
* `Langlands.BaseChange.DiscreteSeriesEllipticTraceSum`: nonvanishing of sums of discrete series
  characters on such sets.
