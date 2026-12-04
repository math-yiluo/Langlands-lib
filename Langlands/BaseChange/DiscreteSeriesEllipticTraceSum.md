# Sums of discrete series characters on the regular elliptic set

Lean module: `Langlands.BaseChange.DiscreteSeriesEllipticTraceSum`.

Let `K` be a nonarchimedean local field of characteristic zero, `0 < n`, `μ` a Haar measure on
`GL_n(K)` (Borel σ-algebra), and `ρ i`, for `i` in a finite type `I` with a chosen element `i₀`,
irreducible representations of `GL_n(K)` on a common space `W` with
`JacquetLanglands.IsSquareIntegrable (ρ i)`. Write `tr ρ i (f)` for
`Character.distribution μ (ρ i) _ f`. The module proves that `∑ i, tr ρ i (f)` is not identically
zero on test functions supported in the regular elliptic set, nor on test functions supported in
any open set of regular semisimple elements that comes arbitrarily close to every regular
elliptic element. These are derived assertions, stated for their use in Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, Duke Math. J. 78 (1995),
§8.12 (printed p. 178), for the family of Galois conjugates of a discrete series representation.
The source deduces the nonvanishing from the linear independence of characters on the elliptic
set. The Lean proof uses a pseudo-coefficient and elliptic trace determination instead.

## Results

* `exists_hasCentralCharacterRep_of_isSquareIntegrable`: a square-integrable representation of
  `GL_n(K)` has a central character `χ` (`HasCentralCharacterRep ρ χ`). It is part of the data of
  `IsSquareIntegrableModCenter` for any Haar measure on the central quotient.
* `exists_ellipticSupported_sum_distribution_ne_zero`: there is a Schwartz–Bruhat `f` with
  `IsEllipticSupported f` and `∑ i, tr ρ i (f) ≠ 0`.
* `exists_supported_sum_distribution_ne_zero`: let `U ⊆ GL_n(K)` be open, consist of regular
  semisimple elements, and meet every neighbourhood of every regular elliptic element. Then there
  is a Schwartz–Bruhat `f` with `f g ≠ 0 → g ∈ U` and `∑ i, tr ρ i (f) ≠ 0`.

## Proof of `exists_ellipticSupported_sum_distribution_ne_zero`

Suppose the sum vanishes on every elliptically supported `f`.

1. **Elliptic trace determination.** By `ellipticTraceDetermination` (coefficients `1`), the sum
   vanishes on every `f` whose orbital integrals vanish at all regular semisimple elements that
   are not elliptic (`OrbitalIntegralsVanishOffElliptic μ f`).
2. **A pseudo-coefficient.** Let `χ i` be a central character of `ρ i`. By
   `exists_pseudoCoefficient_properInducedCharacter_eq_zero`, whose Paley–Wiener input is
   `TwistedLeviPaleyWiener.twistedTracePaleyWiener_of_jacquetDescent_discrete` applied to the
   Library's `twistedLeviJacquetDescent` and `twistedLeviDiscretePaleyWiener`, there is a
   pseudo-coefficient `φ` of `ρ i₀` for `χ i₀`: `tr ρ i₀ (φ) = 1`, `tr π (φ) = 0` for every
   irreducible tempered `π` with central character `χ i₀` not equivalent to `ρ i₀`, and the
   character of every representation parabolically induced from an irreducible admissible
   representation of a proper standard Levi subgroup vanishes at `φ`.
3. **Central translates.** For `z` in the center `Z`, the left translate `L_z φ` still kills all
   properly induced characters: `z` acts on such an induced representation by a scalar
   (`exists_smul_smoothInduced_center`), and the character at `L_z φ` is that scalar times the
   character at `φ` (`distribution_leftTranslate_of_smul`). Hence the orbital integrals of
   `L_z φ` vanish off the elliptic set
   (`orbitalIntegralsVanishOffElliptic_of_properInducedVanishing`, with
   `properInducedVanishingOrbital`). This orbital-support input corresponds to Arthur–Clozel,
   *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
   Chapter 1, Lemma 2.12 (ii) (printed p. 19), on the twisted orbital integrals of a
   pseudo-coefficient of one `σ`-discrete representation, here with `σ = 1`. By step 1, and again by
   `distribution_leftTranslate_of_smul` for `ρ i`,
   `∑ i, χ i (z) · tr ρ i (φ) = 0` for every `z ∈ Z`.
4. **Linear independence.** Group the indices by the character `ψ_i = χ i` of `Z` (as a monoid
   homomorphism to `ℂ`). Dedekind's linear independence of characters
   (`linearIndependent_monoidHom`) makes the coefficient of each distinct character vanish. In
   particular `∑_{i : χ i = χ i₀} tr ρ i (φ) = 0`.
5. **Counting.** For `i` with `χ i = χ i₀`, `ρ i` has central character `χ i₀` and is tempered
   (`isTemperedRep_of_isSquareIntegrable`). So `tr ρ i (φ)` is `1` if `ρ i ≅ ρ i₀`
   (`Character.distribution_eq_of_equiv`) and `0` otherwise. The sum in step 4 is the number of
   such `i` equivalent to `ρ i₀`, at least `1` because of `i₀`. This is a contradiction.

## Proof of `exists_supported_sum_distribution_ne_zero`

Take `f₁` from the previous theorem and suppose the sum vanishes on every `f` supported in `U`.
By Harish-Chandra's local integrability theorem (`characterLocalIntegrability`), each `ρ i` has a
locally integrable character function `Θ i` that represents `tr ρ i` and is locally constant
near every regular semisimple element. So `Θ = ∑ i, Θ i` represents the sum. It is locally
constant at every point of `U`, and integrates to zero against all test functions supported in
the open set `U`, so it vanishes on `U` (`eq_zero_of_forall_integral_mul_eq_zero` of
`Langlands.BaseChange.EllipticTraceDeterminationReduction`). At a regular elliptic `g`, `Θ` is
constant on a neighbourhood of `g`, which meets `U`; hence `Θ g = 0`. Since `f₁` is supported
in the regular elliptic set, `∑ i, tr ρ i (f₁) = ∫ f₁ Θ dμ = 0`, a contradiction.
