# Proof of the totally complex reduction of Harris's Proposition 4.8 with multiplicity and supercuspidal descent B5

The theorem `Langlands.Global.Harris.proposition48ExactStabilizerMultiplicityReductionTC`
has exactly the type
`Proposition48ExactStabilizerMultiplicityReductionTCStatement.{uF, uV}` of
`Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`, for arbitrary
independent universes `uF` and `uV`. It consumes the published conjunction of
twenty-two inputs and concludes
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. It adds no premise and
no axiom; the inspected axioms are `propext`, `Classical.choice` and `Quot.sound`. It
proves none of the inputs.

The statement differs from
`Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement` in two inputs:
input 10 is the totally complex singleton branch with multiplicity
`Proposition48ExactStabilizerMultiplicitySingletonBranchTCStatement`, whose fifth
premise is the totally complex form of B5
(`CyclicWeakBaseChangeSupercuspidalTCStatement`), and input 18 is that form of B5. In
the restricted form, input 10 is the totally complex restricted singleton branch with
multiplicity, whose fifth premise is the totally complex form of B5r
(`RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement`), and input 18 is that form
of B5r. The other twenty inputs and the conclusion are the same. The theorem is a
corollary of `proposition48ExactStabilizerRestrictedMultiplicityReductionTC` (module
`HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionTCProof`).

## Declarations of the module

* `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidalTC_of_cyclicWeakBaseChangeSupercuspidalTC`:
  the totally complex form of B5 implies that of B5r, at the same universes
  `uF uE uV uW`. Both assume `[NumberField.IsTotallyComplex F]`, and neither assumes
  `IsUnramifiedAtInfinitePlaces F E`. B5r has, besides the hypotheses of B5, a second finite place
  `v' ≠ v` of `F` with exactly one place `w'` of `E` above it, and supercuspidality of
  the component at `w'` of the same presentation; its conclusion is that of B5. The
  proof introduces all hypotheses of B5r and applies B5 to those of B5, leaving `v'`,
  `w'`, the inequality, the uniqueness at `v'` and the supercuspidality at `w'` unused.
* `Langlands.Global.Harris.proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTC_of_singletonBranchTC`:
  given the totally complex form of B5 at the universes `0, 0, uV, uV`, the totally
  complex singleton branch with multiplicity implies the totally complex restricted
  singleton branch with multiplicity. The two have the same premises except the fifth
  and the same body. Given the seven premises of the restricted branch, the proof
  applies the singleton branch to them with the fifth replaced by the given form of
  B5; the B5r premise is not used.
* `Langlands.Global.Harris.proposition48ExactStabilizerMultiplicityReductionTC`: the
  exact target.

## The proof of the target

The twenty-two conjuncts are destructured. The totally complex restricted reduction is
applied to the conjunction that keeps inputs 1–9, 11–17 and 19–22 and replaces:

* input 10 by the totally complex restricted singleton branch with multiplicity
  obtained from the given branch and input 18 by the second lemma;
* input 18 by the totally complex form of B5r obtained from that of B5 by the first
  lemma.

The restricted reduction then gives `Proposition48ExactStabilizerSpacedStatement`.

## Provenance

The implication is the one described in Section 3 of the Markdown of
`HarrisProposition48ExactStabilizerRestrictedDescentStatement` for the published
reductions ("The restricted forms imply the published ones", "The same holds for the
TC forms"), applied to the forms with Theorem 1.2 with multiplicity of
`HarrisProposition48MultiplicityStatement`. It is a logical consequence of the
statements and uses no further mathematics. The underlying result is M. Harris, *The
local Langlands conjecture for GL(n) over a p-adic field, n < p*, Invent. Math. 134
(1998), 177–210 (`harris-1998-local-langlands`), Proposition 4.8 (printed p.201) and
its proof (printed pp.201–203), with condition (4.12) from the proof of Lemma 4.7
(printed p.204), and Theorem 1.2 with multiplicity is that of G. Henniart, *Sur la
conjecture de Langlands locale pour GL_n*, J. Théor. Nombres Bordeaux 13 (2001)
(`henniart-2001-langlands-locale-gln-jtnb`), §5.5 (printed pp.178–179). The converse
implications are not claimed.
