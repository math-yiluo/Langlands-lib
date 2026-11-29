# σ-elliptic twisted pseudo-coefficients: a reduction

The module `Langlands.BaseChange.TwistedCuspidalPseudoCoefficientExistenceReduction` proves
that `TwistedCuspidalPseudoCoefficientExistenceStatement` (module
`Langlands.BaseChange.TwistedCuspidalPseudoCoefficientExistenceStatement`) follows from three
statements of the Library, at the same universe parameters `u`, `v`, `uW` (those of `F`, `E`
and the representation carriers).

## Statement

`TwistedCuspidalPseudoCoefficientExistenceReductionStatement.{u, v, uW}` is the implication

```
TwistedTracePaleyWienerStatement →
  ProperInducedVanishingOrbitalStatement →
    TwistedCharacterLocalIntegrabilityStatement →
      TwistedCuspidalPseudoCoefficientExistenceStatement
```

with every statement at `.{u, v, uW}`. The premises are:

- `TwistedTracePaleyWienerStatement` (module `Langlands.BaseChange.TwistedPaleyWienerStatement`)
  says that every compactly dominated linear functional on distributions that is regular on induced
  families is realized by a test function on the twisted characters of irreducible admissible
  representations (Rogawski 1988, Proposition 11.2, and Henniart–Lemaire 2011, II.5.7).
- `ProperInducedVanishingOrbitalStatement` (module
  `Langlands.BaseChange.ProperInducedVanishingOrbitalStatement`) says that a test function on
  `GL_{r+1}(E)` whose twisted traces vanish on the irreducible representations properly induced
  from irreducible admissible σ-stable Levi data has σ-orbital integrals vanishing off the
  σ-elliptic set (Henniart–Lemaire 2011, II.5.14, Proposition 2 (2), and Arthur–Clozel 1989,
  Chapter 1, Lemma 2.12 (ii)).
- `TwistedCharacterLocalIntegrabilityStatement` (module
  `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement`) gives a locally integrable
  twisted character function `Θ` (`IsTwistedCharacterFunction`) for an irreducible admissible
  representation with a σ-intertwiner. The function is locally constant at the σ-regular elements
  (Clozel 1987, §3.3, Theorem 1, and Arthur–Clozel 1989, Chapter 1, Proposition 2.2).

## Proof

`twistedCuspidalPseudoCoefficientExistenceReduction` proves the statement. Fix `F`, `E`, `σ`,
`l`, `n = r + 1 > 0`, a σ-discrete series `τ` with central character `χ`, `A : τ ≅ τ^σ` and a
Haar measure `μ` on `GL_n(E)` with its Borel σ-algebra.

1. **Clauses (a) and (b).** Apply
   `twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting` (module
   `Langlands.BaseChange.TwistedProperInducedPseudoCoefficient`) to the Paley–Wiener premise
   and `twistedPseudoCoefficientSpectrumSplitting` (module
   `Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting`). The latter gives a
   splitting of the twisted character space into the unramified orbit span of `τ` and the
   complementary span containing proper inductions, with the spanning inclusion on all
   irreducible twisted distributions. The result is `φ ∈ C^∞_c(GL_n(E))` that is a twisted
   pseudo-coefficient of `(τ, A)` and whose twisted traces vanish on the irreducible properly
   induced representations.
2. **Clause (c).** `ProperInducedVanishingOrbitalStatement` at `r`, applied to `μ`, `φ` and
   clause (b), gives `SigmaOrbitalIntegralsVanishOffElliptic σ l μ ⇑φ`.
3. **Clause (d).** `TwistedCharacterLocalIntegrabilityStatement` gives the twisted character
   function `Θ` of `(τ, A)` (a σ-discrete series is irreducible), locally constant at
   σ-regular points.
   - *Invariance.* For σ-regular `δ` and `x ∈ GL_n(E)`, the element `x⁻¹ δ x^σ` is σ-regular
     because it is norm-associated with the same regular semisimple `γ ∈ GL_n(F)` as `δ`
     (`IsNormAssociated.twistedConj`). At both points `Θ` is locally constant, so its values there are
     local twisted character values (`IsTwistedCharacterFunction.hasTwistedCharacterValue`).
     Local twisted character values are invariant under twisted conjugation
     (`HasTwistedCharacterValue.twistedConj`, using `A ∘ τ(g) = τ(g^σ) ∘ A`) and unique
     (`HasTwistedCharacterValue.unique`), so `Θ(x⁻¹ δ x^σ) = Θ(δ)`.
   - *Integrability and nonvanishing.* `Θ` is locally integrable and `φ` is continuous with
     compact support, so `φ Θ` is integrable. By the defining property of `Θ` and clause (a),
     `∫ φ Θ dμ = tr(τ(φ) ∘ A) = 1 ≠ 0`.
   - `exists_isOpen_sigmaElliptic_sigmaOrbitalIntegral_ne_zero` (module
     `Langlands.BaseChange.SigmaEllipticOrbitalNonvanishing`), applied to `φ`, `Θ` and clause
     (c), gives a nonempty open set of σ-elliptic elements on which every σ-orbital integral of
     `φ` is nonzero, which is clause (d).

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.5.7 (twisted trace Paley–Wiener, p. 105),
  II.5.10–II.5.13 (spectral construction, pp. 108–114), II.5.14 (Propositions 1 and 2 with
  proofs, Corollaire 2, pp. 114–117), and II.2.4, Remarque (regular orbital local constancy,
  p. 65).
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Math. Studies 120 (1989), Chapter 1, Proposition 2.2 (local integrability,
  p. 11), Corollary 2.10 and Lemma 2.12 (pp. 18–19).
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
  §3.3, Theorem 1 (p. 153).
- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc.
  309 (1988), Proposition 11.2 (p. 228).
