# Descent of σ-discrete series of `GL_n` on regular test functions (proof)

Module `Langlands.BaseChange.SigmaDiscreteRegularDescent`, namespace
`Langlands.BaseChange`.

- `sigmaDiscreteRegularDescent` proves
  the exact Library proposition
  `Langlands.BaseChange.SigmaDiscreteRegularDescentStatement.{u, v, uV, uW}` at all four
  universe parameters.
  [Statement](SigmaDiscreteRegularDescentStatement.md)

## The result

Let `F` be a nonarchimedean local field of characteristic zero and `E/F` a cyclic field
extension of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`). Let `ρ` be a σ-discrete
series of `GL_n(E)` on a complex vector space in `Type uW`, and `A : SigmaIntertwiner σ n ρ` an
isomorphism of `ρ` onto its σ-conjugate. Then there are an irreducible admissible
square-integrable representation `π` of `GL_n(F)` on a complex vector space in `Type uV` and a
constant `c` with `IsRegularSigmaLift σ l π hπ ρ hρ A c`. That is, `c ≠ 0` and

\[
\operatorname{tr}(\rho(\varphi)\circ A) = c\,\operatorname{tr}\pi(f)
\]

for all Haar measures and all concordant pairs `(φ, f)` with `φ` σ-regularly supported and `f`
regularly supported with `det g ∈ N_{E/F}(Eˣ)` wherever `f g ≠ 0`.

This is the regular-test-function form of Arthur–Clozel, Chapter 1, Theorem 6.2 (b). The
global comparison follows Chapter 1, §6.3 and the parallel argument of Henniart–Lemaire
II.6.16–II.6.17. For characteristic zero, Henniart–Lemaire II.6.1 refers to Arthur–Clozel.

## Proof

The theorem applies the implication `sigmaDiscreteRegularDescentReduction` from
`Langlands.BaseChange.SigmaDiscreteRegularDescentReductionProof`.

```
SigmaDiscreteTwistedGlobalizationStatement.{0, 0, uW, 0} →
  CyclicStableCuspidalDescentTraceIdentityStatement.{0, 0, 0, 0} →
    RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW} →
      SigmaDiscreteRegularDescentStatement.{u, v, uV, uW}
```

The reduction computes the traces directly in rank zero. In positive rank it realizes
`(F, E, σ)` at a distinguished place `v₀` of a cyclic extension `L/K` of number fields. It
applies the three premises at the completion `K_{v₀}` and the algebra `K_{v₀} ⊗_K L`, transports
the identity back to `(F, E)`, and rescales it for the given intertwiner `A`.
[Globalization reduction](SigmaDiscreteRegularDescentReduction.md)

1. **Twisted globalization.** `Langlands.TraceFormula.sigmaDiscreteTwistedGlobalization`
   (module `Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationProof`) proves
   `SigmaDiscreteTwistedGlobalizationStatement` at all of its universe parameters. A σ-discrete
   series at `v₀` is the component of a σ-stable cuspidal automorphic representation with
   unitary central character that is supercuspidal at all places above two split places
   (Henniart–Lemaire II.6.16; Arthur–Clozel I, §6.3).
2. **Descent with a trace identity.**
   `Langlands.TraceFormula.cyclicStableCuspidalDescentTraceIdentity` (module
   `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityProof`) proves
   `CyclicStableCuspidalDescentTraceIdentityStatement` at all of its universe parameters. Such
   a cusp is a weak base change of a cuspidal representation `π` with unitary central
   character, and the regular trace identity with norm determinants holds at `v₀`. This step
   compares the simple trace formula with its twisted form (Arthur–Clozel I, Lemmas 2.4–2.5 and
   §6.3, and Henniart–Lemaire II.6.17). It uses the fibre theorem of Arthur–Clozel III,
   Theorem 3.1 to identify the traces on norm-determinant tests of the cuspidal candidates
   supplied by the comparison.
3. **Square-integrability of the local descent.** `sigmaDiscreteEllipticOrbitalTest` supplies
   a test function with nonzero twisted trace whose σ-orbital integrals vanish off the
   σ-elliptic set. With `twistedCharacterLocalIntegrability`,
   `sigmaDiscreteEllipticNonvanishingReduction` gives
   `SigmaDiscreteEllipticNonvanishingStatement.{0, 0, uW}`, which supplies a test function
   supported in the σ-elliptic set with nonzero twisted trace (Henniart–Lemaire II.5.14,
   Corollaire 2, and Arthur–Clozel I, Lemma 2.12 (i)). Applying
   `regularSigmaLiftSquareIntegrableFromEllipticNonvanishing` gives
   `RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW}`. The regular lift identity
   transfers nonvanishing to the ordinary elliptic set, and the genericity and unitarizability
   of the local descent then give square-integrability (Henniart–Lemaire II.4.8 and
   Arthur–Clozel I, Lemmas 2.11–2.12).
   [Orbital tests](SigmaDiscreteEllipticOrbitalTest.md) ·
   [Elliptic nonvanishing](SigmaDiscreteEllipticNonvanishingReduction.md) ·
   [Square-integrability criterion](RegularSigmaLiftSquareIntegrableReduction.md)

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Universes

`F : Type u`, `E : Type v`, the σ-discrete series on a space in `Type uW` and the descended
representation on a space in `Type uV`. All four universe parameters are free. The number
fields, completions and global presentations used inside the reduction live in `Type`, and the
local square-integrability criterion is used with its σ-discrete series in `Type uW`.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula* (1989). Chapter 1, Lemmas 2.4–2.5 (printed pp. 13–15), Lemmas 2.11–2.12
  (pp. 18–19), Theorem 6.2 (b) (p. 51) and §6.3 (pp. 54–57), and Chapter 3, Theorem 3.1
  (p. 201). Source `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Original text](https://www.claymath.org/library/cw/arthur/pdf/30.pdf)
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GLₙ en
  caractéristique non nulle*, Mém. SMF 124 (2011). II.4.8 (printed p. 91), II.5.14
  (Corollaire 2), II.6.1 (p. 118) and II.6.16–II.6.17 (pp. 131–132).
  Source `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
  [Original text](https://www.numdam.org/item/10.24033/msmf.436.pdf)
