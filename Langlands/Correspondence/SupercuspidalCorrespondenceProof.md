# The supercuspidal local Langlands correspondence for `GL_n`: proof

The module `Langlands.Correspondence.SupercuspidalCorrespondenceProof` proves the proposition
`Langlands.Correspondence.SupercuspidalCorrespondenceStatement.{uF, uP, uA}` of
`Langlands/Correspondence/SupercuspidalSpecification.lean`: for every prime `p`, every p-adic
field `F` and every positive rank `n`, there is exactly one family of rankwise bijections
between the classes of continuous irreducible `n`-dimensional representations of the Weil
group of `F` and the classes of supercuspidal representations of `GL_n(F)`, with geometric
reciprocity in rank one, compatibility of determinant and central character, of character
twists and contragredients, and equality of the pair L- and epsilon-factors for every
nontrivial additive character. The field universe `uF`, the parameter-carrier universe `uP`
and the representation-carrier universe `uA` stay independent.

The theorem is `Langlands.Correspondence.supercuspidalCorrespondence`; its type is the
statement itself, with no hypotheses.

## Source

The existence of the correspondence is due to Harris and Taylor (*The geometry and cohomology
of some simple Shimura varieties*, Annals of Mathematics Studies 151, 2001) and, by the route
followed here, to Henniart (*Une preuve simple des conjectures de Langlands pour GL(n) sur un
corps p-adique*, Invent. Math. 139 (2000), 439–455, Théorème 1.1).

## The implemented proof

The proof is one application of the Library reduction
`Langlands.Henniart.Extension.supercuspidalCorrespondenceHenniartSupercuspidalConductor`, which
derives `SupercuspidalCorrespondenceStatement.{uF, uP, uA}` from three propositions. The module
supplies each one by a theorem:

1. **Candidate existence**, `Langlands.Henniart.CandidateExistenceStatement` at universes
   `.{uF, uP, uA, uP, uF}` (Henniart 2000, Théorème 3.1 with §§3.7–3.8: for each irreducible
   Weil representation, a supercuspidal candidate with Henniart's properties). It is the theorem
   `Langlands.Henniart.candidateExistence` of `Langlands.Correspondence.HenniartCandidateExistenceProof`,
   which derives it from the geometric endpoint of Harris's Theorem 1.2 with multiplicity for
   CM fields and the restricted cyclic transfer inputs; that module's Markdown describes the
   derivation.
2. **Numerical surjectivity**, `Langlands.Henniart.NumericalSurjectivityStatement.{uF, uP, uA}`
   (Henniart 1988, Théorème 1.2: for each conductor stratum the numbers of irreducible Weil
   classes and of supercuspidal classes agree, so the candidate injection is onto). It is the
   theorem `Langlands.Henniart.numericalSurjectivity`.
3. **The conductor exponent of supercuspidal representations**, the theorem
   `Langlands.Conductor.supercuspidalPadicConductorExponent.{uF, uA}`.

The reduction itself follows Henniart 2000, §4.3: through
`supercuspidalCorrespondenceHenniartInduction` it combines candidate existence with a
surjectivity step that uses numerical surjectivity and with candidate finiteness that uses the
conductor exponent. The Markdown of `HenniartSupercuspidalConductorReductionProof` describes it.
This module adds no further argument.

## Universes

The reduction asks for candidate existence at `.{uF, uP, uA, uP, uF}`: field universe `uF`,
Weil-carrier universe `uP`, supercuspidal-carrier universe `uA`, local-constant universe `uP`
and quotient universe `uF`. `candidateExistence` holds at five independent universes, so this
instance is taken directly. Numerical surjectivity is used at `.{uF, uP, uA}` and the conductor
exponent at `.{uF, uA}`, the universes of the target.
