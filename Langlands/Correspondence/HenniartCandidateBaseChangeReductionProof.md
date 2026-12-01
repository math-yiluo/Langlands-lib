# Proof of Henniart's route with the candidate compatible with cyclic base change

The module proves `Langlands.Henniart.supercuspidalCorrespondenceHenniartCandidateBaseChange`, of type
`SupercuspidalCorrespondenceHenniartCandidateBaseChangeStatement.{uK, uW, uV}` (module
`Langlands.Correspondence.HenniartCandidateBaseChangeReductionStatement`), with the universes of p-adic
fields (`uK`), of Weil representation carriers (`uW`) and of supercuspidal representation carriers (`uV`)
independent. [Statement](HenniartCandidateBaseChangeReductionStatement.md)

Candidate existence (`CandidateExistenceStatement.{uK, uW, uV, uW, uK}`), the compatibility of the candidate
with cyclic base change of prime degree (`CandidateBaseChangeCompatibilityStatement`), the GL-side upper bound
(I1) (`SupercuspidalStratumUpperBoundStatement`), the Laumon–Deligne count (LD)
(`LaumonDeligneCountStatement`), the supercuspidal twist Swan bound (`SupercuspidalTwistSwanBoundStatement`)
and the existence of Artin conductors (`WeilArtinConductorExistenceStatement`) imply
`Correspondence.SupercuspidalCorrespondenceStatement`: for every prime `p` and every p-adic field there is
exactly one supercuspidal correspondence. Besides the six premises, the proof uses only theorems proved in the
Library; it adds no hypothesis and no axiom.

## The proof

The proof introduces the six premises, `hCE` (candidate existence), `hBC` (compatibility with cyclic base
change), `hI1`, `hLD`, `hTS` (twist Swan bound) and `hWA` (Artin conductor existence), and composes three
theorems of the Library, all at the universes `uK, uW, uV`.

1. **Input (I4) from the candidate.** `candidateCompatibleNumericalInjectionsReduction` (module
   `Langlands.Correspondence.HenniartCandidateCompatibleInjectionsReductionProof`) proves
   `CandidateCompatibleNumericalInjectionsReductionStatement`; applied to `hCE` and `hBC` it gives
   `CompatibleNumericalInjectionsStatement`, input (I4): given numerical surjectivity below a rank bound, every
   cyclic prime-degree step has numerical injections up to that bound that are compatible with one weak base
   change and reflect Galois invariance on the top field.
   [Reduction of (I4)](HenniartCandidateCompatibleInjectionsReductionProof.md)
2. **Numerical surjectivity from the descent.** `numericalDescent` (module
   `Langlands.Correspondence.HenniartNumericalDescentProof`) proves `NumericalDescentStatement`; applied to
   `hI1`, `hLD`, the (I4) of step 1, `hTS` and `hWA`, it gives a conjunction of three statements, of which the
   proof takes the middle one, `NumericalSurjectivityStatement` (Henniart 1988, Théorème 1.2, second
   assertion: every numerical injection is surjective). The first and third conjuncts (the refined counts at
   every slope and rank bound, and the orbit counts by conductor) are not used.
   [Conditional descent](HenniartNumericalDescentProof.md)
3. **The correspondence.** `Extension.supercuspidalCorrespondenceHenniartSupercuspidalConductor` (module
   `Langlands.Correspondence.HenniartSupercuspidalConductorReductionProof`) proves
   `Extension.SupercuspidalCorrespondenceHenniartSupercuspidalConductorStatement`: candidate existence,
   numerical surjectivity and the conductor theorem for supercuspidal representations of p-adic fields give
   the supercuspidal correspondence. The proof applies it to `hCE`, the numerical surjectivity of step 2 and
   `Conductor.supercuspidalPadicConductorExponent` (module
   `Langlands.Representation.Conductor.SupercuspidalPadicConductorExponentProof`), the Library's proof of
   `Conductor.SupercuspidalPadicConductorExponentStatement` (JPSS 1981, Theorem (5.1), for supercuspidal
   representations), at the universes `uK, uV`.
   [Henniart's reduction](HenniartSupercuspidalConductorReductionProof.md)
   [Conductor theorem](../Representation/Conductor/SupercuspidalPadicConductorExponentProof.md)

Candidate existence `hCE` is used twice: in step 1, where with `hBC` it supplies (I4), and in step 3, as the
first premise of Henniart's reduction. The compatibility premise `hBC` is used only in step 1, and the
premises `hI1`, `hLD`, `hTS` and `hWA` only in step 2.
