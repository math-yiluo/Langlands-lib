# Elliptic pseudo-coefficients for the discrete series of `GL_n(F)`: a reduction

The module `Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction` proves that
`CuspidalPseudoCoefficientExistenceStatement` (module
`Langlands.BaseChange.CuspidalPseudoCoefficientExistenceStatement`) follows from four statements
of the Library, at the same universe parameters `u`, `uV` (those of `F` and of the
representation carriers). The module does not prove the four premises.

## Statement

`CuspidalPseudoCoefficientExistenceReductionStatement.{u, uV}` is the implication

```
TwistedTracePaleyWienerStatement.{u, u, uV} →
  ProperInducedVanishingOrbitalStatement.{u, u, uV} →
    DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV} →
      SquareIntegrableCharacterNearIdentityStatement.{u, uV} →
        CuspidalPseudoCoefficientExistenceStatement.{u, uV}
```

The first two premises concern a cyclic extension `E/F` with generator `σ`. They are used only
for `E = F`, `σ = 1`, `l = 1` (`isCyclicAlgebra_one`), which is why the second universe
parameter is `u`. The premises are:

- `TwistedTracePaleyWienerStatement` (module `Langlands.BaseChange.TwistedPaleyWienerStatement`):
  every compactly dominated linear functional on distributions of `GL_n(E)` that is regular on
  induced families is realized by a test function on the twisted characters of irreducible
  admissible representations (Rogawski 1988, Proposition 11.2; Henniart–Lemaire 2011, II.5.7).
- `ProperInducedVanishingOrbitalStatement` (module
  `Langlands.BaseChange.ProperInducedVanishingOrbitalStatement`): a test function whose twisted
  traces vanish on the irreducible properly induced representations has σ-orbital integrals
  vanishing off the σ-elliptic set. This is the descent argument in the proof of
  Henniart–Lemaire 2011, II.5.14, Proposition 2 (2), stated for arbitrary compactly supported
  test functions; the proposition itself concerns fixed-central-character pseudo-coefficients.
- `DeterminantSliceEllipticOrbitalCharacterStatement` (module
  `Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement`): for a test function
  with clauses (a) and (b) of the target that is normalized on determinant slices
  (`IsDeterminantSliceNormalized`), the orbital integral at a regular elliptic `γ` with
  `|det γ| = 1` is a positive multiple of the complex conjugate of the character value of `π`
  at `γ` (Henniart–Lemaire 2011, II.4.10, Lemme 1, as used in II.6.7).
- `SquareIntegrableCharacterNearIdentityStatement` (module
  `Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement`): the character of
  an irreducible square-integrable representation is a nonzero constant on the regular
  elliptic elements of a neighbourhood of `1` (Henniart–Lemaire 2011, II.6.7).

## Proof

Helper results proved in this module:

- `leviAut_one_apply`, `leviSigmaIntertwinerOne`, `smoothInducedSigmaIntertwiner_one_toLinearMap`.
  For `σ = 1`, the entrywise action on a Levi product is the identity. So the identity map is
  an isomorphism `Ξ ≅ Ξ ∘ σ` for every representation `Ξ` of a Levi product, and the induced
  σ-intertwiner `TwistedPaleyWiener.inducedSigmaIntertwiner 1 B Ξ (identity)` of
  `Ind_B(Ξ) = Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))` is the
  identity.
- `exists_pseudoCoefficient_properInducedCharacter_eq_zero` gives clauses (a) and (b)
  (step 1 below).

`cuspidalPseudoCoefficientExistenceReduction` proves the statement. Fix `F`, `n = r + 1 > 0`
with the Borel σ-algebra on `GL_n(F)`, an irreducible admissible square-integrable `π` on
`V : Type uV` with central character `χ`, and a Haar measure `μ`.

1. **Clauses (a) and (b) for a first test function `f₀`.** Since `π` is irreducible and
   square-integrable, it is a σ-discrete series for `σ = 1`
   (`isSigmaDiscreteSeries_one_of_isSquareIntegrable` with `squareIntegrableNotInduced`).
   Take the identity σ-intertwiner `sigmaIntertwinerOne`.
   - If `n = 1` there is no standard block shape with two blocks, so (b) is vacuous.
     `twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting` (module
     `Langlands.BaseChange.TwistedProperInducedPseudoCoefficient`), applied to the Paley–Wiener
     premise and `twistedPseudoCoefficientSpectrumSplitting`, gives a twisted
     pseudo-coefficient. It is a pseudo-coefficient by
     `isPseudoCoefficient_of_isTwistedPseudoCoefficient_of_eq_refl`.
   - If `n ≥ 2`, `twistedProperInducedFunctionalExistence_of_spectrumSplitting` gives a linear
     functional `Φ` on distributions. `Φ` is compactly dominated and regular on induced
     families. It takes the value `1` at the character of `π`, vanishes at the twisted
     characters of the irreducible tempered representations with central character `χ` that
     are not isomorphic to `π`, and vanishes on `sigmaProperInducedSpan`. The Paley–Wiener
     premise gives `f₀` with `Φ(Θ) = Θ(f₀)` for every irreducible twisted character `Θ`. So
     `f₀` is a twisted pseudo-coefficient, hence a pseudo-coefficient of `π`: clause (a).

     For (b), let `Ξ` be an irreducible admissible representation of a proper standard Levi
     product with `Ind_B(Ξ)` admissible. `Ind_B(Ξ)` need not be irreducible. The functional
     `Λ = Φ − (evaluation at f₀)` vanishes on all irreducible twisted characters, so by
     `dual_twistedDistribution_inducedSigma_eq_zero` (module
     `Langlands.BaseChange.InducedTwistedCharacterSpan`) it vanishes at the twisted character
     of `Ind_B(Ξ)` with the induced σ-intertwiner. That twisted character lies in
     `sigmaProperInducedSpan` (`twistedDistribution_mem_sigmaProperInducedSpan`), where `Φ`
     vanishes. Hence its value at `f₀` is `0`. With σ-intertwiner the identity
     (`smoothInducedSigmaIntertwiner_one_toLinearMap`), the twisted character is the character
     (`twistedDistribution_one`). So `tr Ind_B(Ξ)(f₀) = 0`.
2. **Normalization on determinant slices.** Since `π` is irreducible, its carrier `V` is
   nonzero (the group may act trivially, as for a character when `n = 1`). Pick `v ≠ 0` in `V`
   and an open subgroup `K_v` fixing `v`. `Hecke.TestFunction.commonCompactOpenBiInvariance` gives an open
   subgroup `K ≤ K_v` under which `f₀` is left invariant. `χ` is trivial on the central
   elements of `K`, since they fix `v`. `exists_sliceNormalized_average` (module
   `Langlands.BaseChange.DeterminantSlicePseudoCoefficientReduction`) gives `f` with
   `IsDeterminantSliceNormalized χ ⇑f`. Every distribution that transforms under central left
   translations by `χ` takes the same value at `f` as at `f₀`. Every distribution vanishing at
   all central left translates of the slice cut-offs `sliceCut j f₀` vanishes at `f`.
   - Clause (a) for `f`: the characters of `π` and of the representations `π'` in (a) have
     central character `χ`, so they transform by `χ` (`distribution_leftTranslate_of_smul`).
   - Clause (b) for `f`: central elements act on `Ind_B(Ξ)` by scalars
     (`exists_smul_smoothInduced_center`). So the character at a central translate of
     `sliceCut j f₀` is a multiple of its value at `sliceCut j f₀`. That value is `0` by
     `distribution_smoothInduced_degreeWeight_eq_zero`, which uses (b) for `f₀` for all
     irreducible admissible `Ξ'` on the same carrier.
3. **Clause (c).** `orbitalIntegralsVanishOffElliptic_of_properInducedVanishing` (module
   `Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted`) applies
   `ProperInducedVanishingOrbitalStatement` at `E = F`, `σ = 1`. Its hypothesis, on the
   irreducible inductions, is a special case of (b) for `f`. It gives
   `OrbitalIntegralsVanishOffElliptic μ ⇑f`.
4. **Clause (d).** `determinantSliceEllipticNonvanishing_reduction` (module
   `Langlands.BaseChange.DeterminantSliceEllipticNonvanishingReduction`) proves
   `DeterminantSliceEllipticNonvanishingStatement` from the last two premises. Applied to `f`
   with (a), (b) and the slice normalization, it gives a neighbourhood of `1` on which the
   orbital integrals of `f` at regular elliptic elements are nonzero.

The construction follows the scheme of the Markdown of `CuspidalPseudoCoefficientExistenceStatement`.
The fixed-central-character pseudo-coefficient of Henniart–Lemaire II.5.13 is replaced by
the test function `f₀` from the twisted trace Paley–Wiener theorem. The compact lift is the
determinant-slice average `f`. The cut-off differs from the one sketched in that Markdown,
but plays the same role.

## Sources

- D. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47 (1986), Theorem K,
  printed p. 7 (existence of pseudo-coefficients in `A(G)` for square-integrable
  representations, in the compact-centre setting).
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.5.2–II.5.5 (finite length and twisted traces
  of inductions, printed pp. 100–104); II.5.7 (twisted trace Paley–Wiener, printed p. 105); II.5.13
  (construction of pseudo-coefficients, printed pp. 113–114); II.5.14, Proposition 2
  and its proof (printed pp. 115–117); II.4.10, Lemme 1 (printed p. 93) and II.6.7 (printed pp. 123–124).
- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309
  (1988), Proposition 11.2.
