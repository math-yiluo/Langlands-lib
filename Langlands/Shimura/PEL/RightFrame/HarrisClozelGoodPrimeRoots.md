# Roots of the right-frame polynomial at a good prime

Module `Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots`, namespace
`Langlands.Shimura.KottwitzDual`.

## Setting

`F` is a CM field with totally real subfield `E`, `L ⊆ F` an imaginary quadratic field with
`τ₀ : L → ℂ`, and `Φ = harrisCMSection E (L → F) τ₀` Harris's CM-type section. `C` is a choice of
Harris signature charts for a second-kind involution `σ` of rank `n` (in the last theorem
`n = r + 1` and `σ` comes from a central simple unitary datum `D`). `p` is a rational prime,
`θ : ℂ → ℚ̄_p`, and `w = harrisPlace p θ (Φ C.distinguished)` is the distinguished place of `F`
above `p`, with residue cardinality `q_w`. `clozelFrameEmbedding j` is the complex conjugate of
an embedding `j : k → ℂ`, and `clozelConjugateHeckeCharacter χ` is the complex conjugate of a
Hecke character `χ` (`Langlands.Shimura.Unitary.ClozelFrameSpectrumOrientation`).

## Contents

### Residue cardinalities

* `residuePrime_rationalPrimePlace'`: the residue prime of the place of `ℚ` at `p` is `p`.
* `residueCardinality_eq_pow_inertiaDegree`: for a place `w ∣ p` of a number field,
  `q_w = p^{f_w}`, with `f_w` the inertia degree.
* `complexSqrtPrime_pow_inertiaDegree_eq`: `(√p)^{f_w k} = q_w^{k/2}` in `ℂ`.

### Roots through the conjugated embedding

`roots_map_clozelFrameEmbedding_harrisCM`: let `p` be unramified in `F`, assume `3 ≤ n` or a real
place of `E` other than `C.distinguished`, and let `m` be the local cocharacter of Harris's
central weight (as in `Langlands.Shimura.Unitary.HarrisCMFrameRoots`). Let `π` be a smooth
representation of `G(ℚ_p)` over a field `k` with `k → ℂ`, let `emb : k̄ → ℂ` be a
`k`-embedding, and let `χ` be a Hecke character of `F` unramified at `w`. Suppose every
principal-series parameter `ξ` of `π` over `k̄` satisfies

* `emb(ξ(m(p))) = χ_w(ϖ_p)⁻¹`, where `ϖ_p = primeUnit 𝔭 w` is the image of `p` in `F_w`;
* the complex base-change eigenvalues of `emb ∘ ξ` at `w` form the multiset `e`.

Suppose `conj(e) = e⁻¹`. Then for every square root `sq` of `p` in `k̄`, every right-frame
Kottwitz polynomial `P` of `π` and every uniformizer `ϖ` of `F_w`,

`roots of P through clozelFrameEmbedding (k → ℂ) = { q_w^{(n-1)/2} · μ_w(ϖ) · t : t ∈ e }`,

with `μ = clozelConjugateHeckeCharacter χ`.

Proof. `roots_map_kottwitzFramePolynomial_harrisCM` with `z = χ_w(ϖ_p)⁻¹` gives the roots
through `k → ℂ` as `√p^{f_w(n-1)} χ_w(ϖ_p) t⁻¹`, `t ∈ e`; here `√p^{f_w(n-1)} = q_w^{(n-1)/2}`.
`roots_map_clozelFrameEmbedding` (`ClozelFrameSpectrumOrientation`) passes to the conjugated
embedding using `conj(e) = e⁻¹`: the roots become `q_w^{(n-1)/2} conj(χ_w(ϖ_p)) t`. Finally
`ϖ_p` and `ϖ` have the same valuation at `w` (`p` is unramified, `valued_primeUnit_zpow`), and
`χ` is unramified at `w`, so `χ_w(ϖ_p) = χ_w(ϖ)` (`HeckeCharacter.finiteComponent_eq_of_valued_eq`).

### Good primes

* `exists_finset_isUnramifiedAt_rationalPrime`: a Hecke character `χ` of a number field is
  unramified at every place above every rational prime outside a finite set `S₁`. A Hecke
  character is unramified outside a finite set `S` of finite places
  (`HeckeFunctionalEquation.exists_finset_isUnramifiedAt`); take for `S₁` the prime factors of
  the residue cardinalities of the places in `S`. A place `v ∣ p` in `S` has `q_v = p^{f_v}`,
  so `p ∈ S₁`.
* `nonempty_sqrtPrime_algebraicClosure`: the algebraic closure of a field of characteristic
  zero contains a square root of `p` (a root of `X² - p`, nonzero since `p ≠ 0`).

### Roots for a similitude constituent

`roots_map_clozelFrameEmbedding_of_similitudeConstituent`, on a central simple unitary datum
`D` of rank `n = r + 1` with similitude group `G` and unitary group `G₀`. The hypotheses:

* the three statements `D.SimilitudeRestrictionConstituentStatement`,
  `HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement` and
  `D.UnitaryRestrictedSphericalMatchingStatement`;
* compactness of the adelic quotient of `F`, the central-split-torus character statement
  and connected reductivity of `G₀`;
* `T₀` a closed irreducible summand of `L²(G₀(ℚ)\G₀(𝔸))`, `p` unramified in `F`, `c` an
  unramified chart at `p`, and `3 ≤ r + 1` or a real place of `E` other than `C.distinguished`;
* `P` a cuspidal spectral presentation of a cuspidal realization `S` of `GL_{r+1}` over `F`
  with a unitary form `b`;
* an irreducible admissible constituent `τ_p` of `T₀` at `p` whose unramified base-change
  spectra equal the spectra of the local components of `P` above `p` (`IsUnramifiedBaseChange`);
* a nonzero representation `π_f ≃ π_p ⊗ π^p` of `G(𝔸_f)` over a field `k` with an embedding
  `k → ℂ` and a compatible embedding `k̄ → ℂ`, with `ℂ ⊗_k π_p` irreducible, admissible and
  mapping nontrivially, after restriction to `G₀(ℚ_p)`, into `T₀`;
* a Hecke character `ω` of `L` such that each imaginary quadratic scalar `y ∈ L_u^×` acts on
  `ℂ ⊗_k π_f` as `ω_u(y)`, with `ω` unramified at the place of `L` below `w`;
* `w` outside the exceptional set of `P`, with `P.localComponent w` irreducible and admissible.

Conclusion: for every square root `sq` of `p` in `k̄`, every right-frame Kottwitz polynomial
`P'` of `π_p` and every uniformizer `ϖ` of `F_w`, the roots of `P'` through
`clozelFrameEmbedding (k → ℂ)` are the numbers `q_w^{r/2} μ_w(ϖ) t`, for `t` in the spectrum
`P.spectralSystem.eigenvalues w` of `P` at `w`. Here `μ` is the conjugate of the Hecke
character `ω ∘ N_{F/L}` (`HeckeCharacter.normComp`).

Proof. Apply `roots_map_clozelFrameEmbedding_harrisCM` with `χ = ω ∘ N_{F/L}` and
`e = P.spectralSystem.eigenvalues w`. Its hypotheses are supplied as follows:

* `m` exists by `exists_embeddingCochar_eq_norm_harrisCMCentralWeight`, using that a power of
  the Frobenius permutation fixes Harris's CM scalar weight
  (`frobeniusPerm_pow_fixes_harrisCMScalar`).
* `χ` is unramified at `w` because `ω` is unramified below it
  (`HeckeCharacter.normComp_isUnramifiedAt`).
* `conj(e) = e⁻¹` because the local component of the unitarizable presentation at `w` is
  unitary (`conjSpectrum_eq_inv_cuspidalSpectralPresentation`).
* The central value comes from `algHom_principalSeriesParameter_cocharPoint_eq`
  (`Langlands.Shimura.Unitary.SimilitudeLocalInsertion`), with
  `χ_w(x) = ω_u(N_{F_w/L_u} x)` (`HeckeCharacter.normComp_finiteComponent`).
* The base-change eigenvalues come from `baseChangeEigenvalues_algHom_eq_eigenvalues`
  (`Langlands.Shimura.Unitary.SimilitudeConstituentSpectrum`).

## Origin

The comparison uses Clozel's unramified restriction map in §5.2, (5.17), p. 138, and
his unramified parameter calculation in (5.24)–(5.31), pp. 140–141, with the
CM changes in §5.3, pp. 142–144. [Clozel, Publ. Math. IHÉS 73 (1991)](https://www.numdam.org/item/PMIHES_1991__73__97_0/).

The right-frame Kottwitz polynomial models the characteristic polynomial with the
Frobenius twist in the definition of `V(π_p, E_v)` on p. 656. The proof derives its
roots by combining the local constituent comparison with the calculation for the
Harris charts. [Kottwitz, Invent. Math. 108 (1992)](https://www.cmat.edu.uy/~lessa/rotation/bibliography/Inventiones_Mathematicae-Vol_108.pdf#page=642).

With the character `μ` displayed above and the choice
`j = clozelFrameEmbedding (algebraMap k ℂ)`, the resulting equality has the form of the
root clause of `RightFrame.IsClozelSimilitudeTransfer`
(`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`).
