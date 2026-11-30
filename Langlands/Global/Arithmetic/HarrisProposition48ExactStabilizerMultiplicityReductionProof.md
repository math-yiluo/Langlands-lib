# Proof of the reduction of Harris's Proposition 4.8 with multiplicity and supercuspidal descent B5

The theorem `Langlands.Global.Harris.proposition48ExactStabilizerMultiplicityReduction`
has exactly the type `Proposition48ExactStabilizerMultiplicityReductionStatement.{uF, uV}`
of `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`, for arbitrary
independent universes `uF` and `uV`. It consumes the published conjunction of
twenty-two inputs and concludes
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. It adds no premise and
no axiom; the inspected axioms are `propext`, `Classical.choice` and `Quot.sound`. It
proves none of the inputs.

The statement differs from
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` in two inputs:
input 10 is the singleton branch with multiplicity
`Proposition48ExactStabilizerMultiplicitySingletonBranchStatement`, whose fifth premise
is the supercuspidal descent along cyclic base change B5
(`CyclicWeakBaseChangeSupercuspidalStatement`), and input 18 is B5 itself. In the
restricted form, input 10 is the restricted singleton branch with multiplicity, whose
fifth premise is the restricted descent B5r
(`RestrictedCyclicWeakBaseChangeSupercuspidalStatement`), and input 18 is B5r. The
other twenty inputs and the conclusion are the same. The theorem is a corollary of
`proposition48ExactStabilizerRestrictedMultiplicityReduction` (module
`HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`).

## Declarations of the module

* `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal`:
  B5 implies B5r, at the same universes `uF uE uV uW`. B5r has the hypotheses of B5
  together with the instance `IsUnramifiedAtInfinitePlaces F E`, a second finite place
  `v' ≠ v` of `F` with exactly one place `w'` of `E` above it, and supercuspidality of
  the component at `w'` of the same presentation; its conclusion is that of B5. The
  proof introduces all hypotheses of B5r and applies B5 to those of B5, leaving the
  instance, `v'`, `w'`, the inequality, the uniqueness at `v'` and the supercuspidality
  at `w'` unused.
* `Langlands.Global.Harris.proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch_of_singletonBranch`:
  given B5 at the universes `0, 0, uV, uV`, the singleton branch with multiplicity
  implies the restricted singleton branch with multiplicity. The two branch statements
  have the same premises except the fifth, B5 or B5r, and the same body. Given the
  seven premises of the restricted branch, the proof applies the singleton branch to
  them with the fifth (B5r) replaced by the given B5; the B5r premise is not used.
* `Langlands.Global.Harris.proposition48ExactStabilizerMultiplicityReduction`: the exact
  target.

## The proof of the target

The twenty-two conjuncts are destructured. The restricted reduction is applied to the
conjunction that keeps inputs 1–9, 11–17 and 19–22 and replaces:

* input 10 by the restricted singleton branch with multiplicity obtained from the given
  singleton branch and B5 (input 18) by the second lemma;
* input 18 by B5r obtained from B5 by the first lemma.

The restricted reduction then gives `Proposition48ExactStabilizerSpacedStatement`.

## Provenance

The implication is the one described in Section 3 of the Markdown of
`HarrisProposition48ExactStabilizerRestrictedDescentStatement` for the published
reductions ("The restricted forms imply the published ones"), applied to the forms with
Theorem 1.2 with multiplicity of `HarrisProposition48MultiplicityStatement`. It is a
logical consequence of the statements and uses no further mathematics. The underlying
result is M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`), Proposition
4.8 (printed p.201) and its proof (printed pp.201–203), with condition (4.12) from the
proof of Lemma 4.7 (printed p.204), and Theorem 1.2 with multiplicity is that of
G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
Bordeaux 13 (2001) (`henniart-2001-langlands-locale-gln-jtnb`), §5.5 (printed
pp.178–179). The converse implications are not claimed.
