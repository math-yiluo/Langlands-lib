# Global inputs for compatible pairs of finite-image candidates

The module `Langlands.Correspondence.HenniartCandidatePairGlobalizationTCStatement`
defines one proposition,
`Langlands.Henniart.CertifiedCandidatePairGlobalizationTCStatement.{uK, uW, uV, uP}`,
and proves nothing. It is the implication from seven named global inputs to
`Langlands.Henniart.CertifiedCandidatePairCompatibilityStatement.{uK, uW, uV}`
(module `Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`).

## The conclusion

`CertifiedCandidatePairCompatibilityStatement` says: for a cyclic step `M/L` of
prime degree of p-adic fields (`CyclicPrimeStep`), a weak cyclic base change
`Ch` (`IsWeakCyclicBaseChange`) certified by σ-lifts on supercuspidal classes
for every `σ ≠ 1` (`BaseChange.IsSigmaLiftOnSupercuspidals`), and finite
quotients `q_L`, `q_M` of the absolute Galois groups of `L` and `M`, there are
candidates `Φ_L` at `q_L` and `Φ_M` at `q_M` (`StableMap.IsCandidate`) such that
`Ch ∘ Φ_L = Φ_M ∘ Res` on the classes factoring through `q_L`
(`Numerical.IsCandidatePairBaseChangeCompatible`).

## The inputs

The seven hypotheses, in the order of the Lean implication and at the
universe levels written there:

1. `Langlands.Global.Harris.Proposition48ExactStabilizerStatement.{uK, 0, 0, 0, uP}`
   (module `Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerStatement`):
   Harris (1998), Proposition 4.8, for data whose auxiliary character has the
   exact stabilizer of Harris's condition (4.12). It supplies the cuspidal weak
   automorphic inductions of the Hecke characters used in the globalization.
2. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}`
   (module `Langlands.Automorphic.AssociatedFactorTCStatement`): Henniart (2000),
   Théorème 2.4, over a totally complex base field.
3. `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP}`
   (module `Langlands.Global.Factors.PoleComparisonTCStatement`): Henniart (2000),
   Corollaire 2.4 and Lemme 2.8, in the witnessed relative setting over a
   totally complex base field.
4. `Langlands.Global.PoleComparison.HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW}`
   (same module): the properties of the composite map of Henniart (2000), 3.8,
   over a totally complex base field.
5. `Langlands.BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV}`
   (module `Langlands.BaseChange.SigmaLiftUniquenessStatement`): uniqueness of
   σ-lifts up to isomorphism (Henniart–Lemaire 2011, II.2.9, Remarque (2)).
6. `Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP}`
   (module `Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement`):
   the supercuspidal-support and archimedean-parameter form of the strong cyclic
   lifting theorem for unitary isobaric data (Arthur–Clozel 1989, Chapter III,
   Theorem 5.1).
7. `Langlands.Global.HenniartMonomialCyclicTransferStatement.{uW, uP}`
   (module `Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferStatement`):
   the weak cyclic base change of a cuspidal weak induction of a relatively
   regular conjugate-inverse Hecke character is a unitary isobaric sum whose
   constituents are weakly associated with irreducible unitary relative Weil
   representations, the direct sum of which is the restriction of the induced
   reciprocity representation. It is a derived statement; its Markdown traces
   it to Henniart (2000), §§2.2 and 3.4, the proof of Harris (1998),
   Proposition 4.8, and Arthur–Clozel (1989), Chapter III, Theorem 4.2.

## Origin

The implication is not a statement of the literature. It is the relative
version, for the two ends of a cyclic step at once, of the construction of
candidates through Brauer generators and unramified corrections in Henniart
(2000), §§3.3–3.8 and 4.1. Henniart globalizes one p-adic field `F` and one
finite Galois extension `E/F` (3.3), attaches to Hecke characters the pairs
`(S(X), P(X))` of Harris (3.4–3.6), obtains from Brauer's theorem the classes
factoring through `Gal(E/F)` (3.7), and defines the candidate as the composite
map of 3.7, with the properties listed in 3.8. Here both fields `L` and `M` of
the cyclic step are globalized inside one number field that is Galois over the
two CM bases, the candidates are the composite maps of 3.8 for the two
globalizations, and the comparison of the two candidates on a Brauer generator
is the monomial transfer together with the local support identity of
Arthur–Clozel at the place with a unique place above it.

## Universes

`uK` is the universe of the local fields, `uW` that of the Weil representation
carriers, `uV` that of the local automorphic carriers, and `uP` that of the
global presentations. They are independent, and `uP` does not occur in the
conclusion. The number fields of the inputs are in universe `0`.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`):
  Proposition 4.8 and its proof, printed pp. 201–203; condition (4.12) in the
  proof of Lemma 4.7, printed p. 204.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455
  (`henniart-2000-simple-proof`): Théorème 2.4 and its Corollaire, printed
  p. 445; Lemme 2.8, printed pp. 447–448; §§3.3–3.8, printed pp. 449–451;
  §4.1, printed p. 452.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour
  GL_n en caractéristique non nulle*, Mém. SMF 124 (2011)
  (`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`):
  II.2.9, Proposition and Remarque (2), printed pp. 69–70.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989)
  (`arthur-clozel-1989-base-change`): Chapter III, Theorem 4.2, printed
  pp. 202–203, and Theorem 5.1, printed pp. 212–213.
