# Generic σ-elliptic representations are σ-discrete, from local integrability

The module `Langlands.BaseChange.GenericSigmaEllipticDiscreteFromLocalIntegrability` proves that
`GenericSigmaEllipticDiscreteStatement` follows from the local integrability of twisted
characters alone. The file does not prove `TwistedCharacterLocalIntegrabilityStatement`.

## Statement

`GenericSigmaEllipticDiscreteFromLocalIntegrabilityStatement.{u, v, uW}` is the implication

`TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} →
GenericSigmaEllipticDiscreteStatement.{u, v, uW}`

with the same universe parameters for the field `F`, the cyclic `F`-algebra `E` and the
representation space `W` in the premise and in the conclusion. Both propositions are in the
namespace `Langlands.BaseChange`, each in the module of its name:

- `TwistedCharacterLocalIntegrabilityStatement`: for a nonarchimedean local field `F` of
  characteristic zero, a commutative ring `E` that is a cyclic `F`-algebra of group `⟨σ⟩` of
  order `l` (`IsCyclicAlgebra σ l`; so `E` is a finite reduced commutative `F`-algebra, not
  necessarily a field) with its module topology, an irreducible admissible representation `τ`
  of `GL_n(E)` and an isomorphism `A` of `τ` onto `τ^σ`, the twisted character
  `φ ↦ tr(τ(φ) ∘ A)` is represented by a function `Θ`, locally integrable for every Haar
  measure and locally constant near every σ-regular element (Clozel 1987, Theorem 1;
  Arthur–Clozel 1989, Chapter 1, Proposition 2.2).
- `GenericSigmaEllipticDiscreteStatement`: for a field `E` that is a cyclic `F`-algebra of group
  `⟨σ⟩` of order `l` with its module topology, a generic admissible representation `τ` of
  `GL_{r+1}(E)` with unitary central character, an isomorphism `A : τ ≅ τ^σ`, a Haar measure `μ`
  and a Schwartz–Bruhat function `φ₀` whose σ-orbital integrals vanish off the σ-elliptic set
  with `tr(τ(φ₀) ∘ A) ≠ 0` make `τ` a σ-discrete series (`IsSigmaDiscreteSeries`).

The theorem `genericSigmaEllipticDiscrete_of_twistedCharacterLocalIntegrability` proves the
implication.

## Proof of the implication

The theorem `genericSigmaEllipticDiscreteReduction` (module
`Langlands.BaseChange.GenericSigmaEllipticDiscreteReduction`) proves

`TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} →
SigmaInducedEllipticVanishingStatement.{u, v, uW} →
GenericSigmaNoninducedTemperedStatement.{u, v, uW} →
GenericSigmaEllipticDiscreteStatement.{u, v, uW}`.

The proof applies it to the hypothesis and to the two theorems that prove its second and third
premises at the same universe parameters:

- `sigmaInducedEllipticVanishing : SigmaInducedEllipticVanishingStatement.{u, v, uW}` (module
  `Langlands.BaseChange.SigmaInducedEllipticVanishingProof`): an irreducible admissible
  representation of `GL_n(E)` isomorphic to the smooth induction, from the standard upper block
  parabolic of a block shape with at least two blocks, of a smooth σ-stable representation of
  the Levi product has twisted trace zero on every Schwartz–Bruhat function supported in the
  σ-elliptic set.
- `genericSigmaNoninducedTempered : GenericSigmaNoninducedTemperedStatement.{u, v, uW}` (module
  `Langlands.BaseChange.GenericSigmaNoninducedTemperedProof`): a generic admissible σ-stable
  representation of `GL_{r+1}(E)` with unitary central character that is isomorphic to no such
  induction is tempered.

Thus the only hypothesis that remains is the existence of the twisted character function, which
the reduction uses in its specialization to a field `E`: the function is invariant under
σ-conjugation at σ-regular elements, it would vanish on the σ-elliptic set if `τ` were a
σ-stable proper induction, and the comparison of integrals of concordant functions
(`integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero`) would then give `tr(τ(φ₀) ∘ A) = 0`. The
Markdown of the module `Langlands.BaseChange.GenericSigmaEllipticDiscreteReduction` gives these
steps in full.

## Sources

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.5.8, Lemme and its proof (printed
  p. 106), with II.4.5 (printed pp. 86–88), II.4.7 (printed p. 89) and II.5.15, Proposition 1
  (printed p. 117). The PDF page is the printed page plus 8.
- J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989): Chapter 1, Lemma 2.11 and its proof (printed
  pp. 18–19). The PDF page is the printed page plus 14.
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
  149–167, Theorem 1, for the hypothesis.
