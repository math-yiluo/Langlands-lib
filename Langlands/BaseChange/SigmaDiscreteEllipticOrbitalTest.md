# σ-elliptic orbital test functions for σ-discrete series

Module `Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTest`. The theorem
`Langlands.BaseChange.sigmaDiscreteEllipticOrbitalTest` proves
`Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTestStatement.{u, v, uW}` (module
`Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTestStatement`) with all three universe
parameters free and no added hypothesis. [Statement](SigmaDiscreteEllipticOrbitalTestStatement.md)

## The result

Let `F` be a nonarchimedean local field of characteristic zero and `E` a field that is a cyclic
`F`-algebra of degree `l` with generator `σ`, with its module topology. Let `τ` be an admissible
σ-discrete series representation of `GL_{r+1}(E)`, `A` an isomorphism of `τ` onto `τ^σ` and `μ`
a Haar measure on `GL_{r+1}(E)`. Then some Schwartz–Bruhat function `φ` has σ-orbital integrals
vanishing at every σ-regular element that is not σ-elliptic
(`SigmaOrbitalIntegralsVanishOffElliptic σ l μ ⇑φ`) and twisted trace
`tr(τ(φ) ∘ A) ≠ 0`.

This is the test function of Henniart–Lemaire, *Changement de base et induction automorphe pour
GL_n en caractéristique non nulle*, Mém. SMF 124 (2011), II.5.13 and II.5.14, Proposition 2,
and of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, Corollary 2.10 and Lemma 2.12 (ii).

## The proof

The module has three declarations.

1. The private theorem `sigmaDiscreteProperInducedVanishingTest_of_tracePaleyWiener` derives
   `SigmaDiscreteProperInducedVanishingTestStatement` (module
   `Langlands.BaseChange.SigmaDiscreteProperInducedVanishingTestStatement`) from the twisted
   trace Paley–Wiener theorem `TwistedTracePaleyWienerStatement` (module
   `Langlands.BaseChange.TwistedPaleyWienerStatement`). A σ-discrete series is tempered, and the
   temperedness clause of `IsSigmaDiscreteSeries`, applied to a Haar measure on
   `GL_{r+1}(E)` modulo its centre, supplies a central character `χ` of `τ`. With `χ`, the
   theorem `twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting` (module
   `Langlands.BaseChange.TwistedProperInducedPseudoCoefficient`), applied to the Paley–Wiener
   premise and to `twistedPseudoCoefficientSpectrumSplitting` (module
   `Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting`), gives a twisted
   pseudo-coefficient `φ` of `(τ, A)`. Its twisted trace is zero for every σ-intertwiner of each
   irreducible admissible representation obtained by unnormalized smooth induction from an
   irreducible admissible σ-stable representation of a proper standard Levi subgroup.
   The pseudo-coefficient clause gives
   `tr(τ(φ) ∘ A) = 1`, hence `≠ 0`. This is Henniart–Lemaire, II.5.13 and II.5.14,
   Proposition 2 (1).

2. `sigmaDiscreteEllipticOrbitalTest_of_twistedTracePaleyWiener` takes the twisted trace
   Paley–Wiener theorem as its only premise. It applies `sigmaDiscreteEllipticOrbitalTestReduction`
   (module `Langlands.BaseChange.SigmaDiscreteEllipticOrbitalTestReduction`) to the test
   statement of step 1 and to the Library theorem `properInducedVanishingOrbital` (module
   `Langlands.BaseChange.ProperInducedVanishingOrbital`), which proves
   `ProperInducedVanishingOrbitalStatement`. The theorem takes the trace vanishing for the
   induced representations specified in step 1 and gives vanishing σ-orbital integrals at
   the σ-regular elements that are not σ-elliptic (Henniart–Lemaire, II.5.14,
   Proposition 2 (2), and Arthur–Clozel, Chapter 1, Lemma 2.12 (ii)). The reduction keeps
   the nonzero twisted trace of step 1.

3. `sigmaDiscreteEllipticOrbitalTest` supplies the Paley–Wiener premise by
   `TwistedLeviPaleyWiener.twistedTracePaleyWiener_of_jacquetDescent_discrete` (module
   `Langlands.BaseChange.TwistedPaleyWienerLeviReduction`) applied to two Library theorems on
   the Levi products of `GL_n(E)`, at the universes `u, v, uW`:
   - `TwistedLeviPaleyWiener.twistedLeviJacquetDescent` (module
     `Langlands.BaseChange.TwistedLeviJacquetDescentProof`), the Jacquet descent identity for
     proper twisted inductions, `TwistedLeviJacquetDescentStatement`; and
   - `TwistedLeviPaleyWiener.twistedLeviDiscretePaleyWiener` (module
     `Langlands.BaseChange.TwistedLeviDiscretePaleyWienerProof`), the discrete case of the
     twisted trace Paley–Wiener theorem, `TwistedLeviDiscretePaleyWienerStatement`.

   In Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309
   (1988), the first is Proposition 7.1, Lemma 8.2 and Proposition 9.1, the second is the
   discrete step of the proof of Proposition 11.2, and the twisted trace Paley–Wiener theorem
   itself is Proposition 11.2.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
