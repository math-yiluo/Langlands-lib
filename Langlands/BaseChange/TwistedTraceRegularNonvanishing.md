# Twisted traces are detected by σ-regularly supported test functions

The module `Langlands.BaseChange.TwistedTraceRegularNonvanishing` proves
`TwistedTraceRegularNonvanishingStatement` (module
`Langlands.BaseChange.TwistedTraceRegularNonvanishingStatement`) by the theorem
`twistedTraceRegularNonvanishing`, whose type is exactly
`TwistedTraceRegularNonvanishingStatement.{u, v, uW}` with the three universe parameters free:
the field `F`, the algebra `E` and the representation space `W` vary independently.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `E` a cyclic `F`-algebra of group
`⟨σ⟩` of order `l` with its module topology, and `n` a natural number. For every irreducible
admissible complex representation `τ` of `GL_n(E)`, every isomorphism `A` of `τ` onto its
σ-conjugate `τ^σ` and every Haar measure `μ` on `GL_n(E)`, some Schwartz–Bruhat function `φ`
supported in the σ-regular set has nonzero twisted trace `tr(τ(φ) ∘ A)`.

## Proof

The proof is one application of two theorems of the Library:

- `twistedCharacterLocalIntegrability` (module
  `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) proves
  `TwistedCharacterLocalIntegrabilityStatement.{u, v, uW}`: the twisted character
  `φ ↦ tr(τ(φ) ∘ A)` of such a `τ` and `A` is represented by a single function `Θ` on `GL_n(E)`,
  locally integrable for every Haar measure and locally constant near every σ-regular element
  (Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987),
  Theorem 1; Arthur–Clozel 1989, Chapter 1, Proposition 2.2).
- `twistedTraceRegularNonvanishingFromLocalIntegrability` (module
  `Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`) proves that
  `TwistedCharacterLocalIntegrabilityStatement.{u, v, uW}` implies
  `TwistedTraceRegularNonvanishingStatement.{u, v, uW}`, at the same universe parameters.

The argument of the implication, described in full on the Markdown page of
`Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`, runs as follows. The twisted trace
takes the value `1` on some test function, by the Hecke-corner interpolation of Arthur–Clozel 1989,
Chapter 1, Lemma 6.3 (`exists_twistedDistribution_eq_one`). The σ-singular set is `μ`-null and
the σ-regular set is open (`sigmaRegularOpenConull`). Hence `Θ` is not almost everywhere zero and
is nonzero at some σ-regular element `δ`. Near `δ` the function `Θ` is locally constant, so the
twisted distribution has the local value `Θ(δ) ≠ 0` at `δ`. The indicator function of a small
compact open neighbourhood of `δ` inside the σ-regular set then has twisted trace `Θ(δ)` times the
positive and finite measure of that neighbourhood, which is nonzero.

No hypothesis is left open: both inputs are theorems of the Library, and the proof uses only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique non
nulle*, Mém. SMF 124 (2011), II.2.8, printed pp. 68–69: the twisted character of an irreducible
σ-stable representation is a locally integrable function, locally constant on the σ-regular set,
and twisted characters of pairwise non-isomorphic representations are linearly independent as
functions on the σ-regular set. The statement proved here is the one-representation case of that
independence. Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Math. Studies 120 (1989), Chapter 1, Proposition 2.2, printed pp. 11–12, and
Lemma 6.3, printed p. 52.
