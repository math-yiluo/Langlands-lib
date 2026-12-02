# Reductions of Proposition 4.8 with the restricted cyclic inputs

Module `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionStatement`,
namespace `Langlands.Global.Harris`. Universes `uF` (the local field of the problem) and
`uV` (spectral presentations); the number fields of a `Proposition48Problem` are in `Type`.

The module contains three proposition definitions and proves nothing. Each is a new form
of a published reduction of Harris (1998), Proposition 4.8, in the exact-stabilizer, spaced
form with Harris's Theorem 1.2 with multiplicity:

| New statement | Published reduction | Conclusion (unchanged) |
| --- | --- | --- |
| `Proposition48RestrictedCyclicReductionStatement.{uF, uV}` | `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` | `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}` |
| `Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement.{uF, uV}` | `Proposition48ExactStabilizerMultiplicityReductionStatement` | `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}` |
| `Proposition48AuxiliaryRestrictedCyclicReductionStatement.{uF, uV}` | `Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement` | `Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}` |

The first two published reductions are in the module `HarrisProposition48MultiplicityStatement`,
the third in `HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`; they are
unchanged. Each new statement is an implication from a conjunction of twenty inputs to the
conclusion of the published one. `Proposition48ExactStabilizerSpacedStatement` is
Proposition 4.8 for the data with condition (4.12), even real degree and weights at distance
at least two; `Proposition48AuxiliaryExactStabilizerSpacedStatement` is the same for the
one-place problems (`∀ Q, Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.HasSolution`).

## The inputs

The published reductions have twenty-two inputs. The new ones take the same inputs in the
same order and at the same universe levels, with six substituted and two removed:

| New | Input | Published input in this position | Change |
| --- | --- | --- | --- |
| 1–7 | rank one with complex-place parameters, parity normalization, parity untwist, parameter untwist, Mackey step, inheritance of (4.12) by Mackey children and by the parity correction | the same (inputs 1–7) | none |
| 8 | `Proposition48RestrictedCyclicDistinctnessStatement.{uF, uV}` | `Proposition48ExactStabilizerDistinctnessStatement.{uF, uV}` | new form |
| 9 | `Proposition48RestrictedCyclicPrimeBranchStatement.{uF, uV}` | `Proposition48ExactStabilizerMultiplicityPrimeBranchStatement.{uF, uV}` | new form |
| 10 | `Proposition48RestrictedCyclicSingletonBranchStatement.{uF, uV}` (first and third statement); `Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement.{uF, uV}` (second) | `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement`; `Proposition48ExactStabilizerMultiplicitySingletonBranchStatement` | new forms |
| 11 | `Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV}` | the same | none |
| 12 | `CuspidalSpectralRigidityStatement.{0, uV}` | the same | none |
| 13 | `Proposition48IsobaricInvarianceStatement.{uV}` | the same | none |
| 14 | `RestrictedCyclicRegularInductionStatement.{0, 0, uV, uV}` (B2r) | `CyclicRegularInductionStatement` (B2) | restricted |
| — | removed | `CyclicRegularOrbitLiftStatement` (B3, input 15) | removed |
| 15 | `RestrictedCyclicStableDescentStatement.{0, 0, uV, uV}` (B1r) | `CyclicStableDescentStatement` (B1) | restricted |
| 16 | `CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV}` | the same | none |
| 17 | `RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}` (B5r; first and third statement); `CyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}` (B5; second) | the same in each published reduction | none |
| 18 | `RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV}` (B6r) | `TowerBaseChangeHeckeComponentStatement` (B6) | restricted |
| — | removed | `CyclicPrimeIsobaricBaseChangeStatement` (Arthur–Clozel III.4.2(c), input 20) | removed |
| 19 | `RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV}` | the same | none |
| 20 | `CuspidalComplexParameterBridgeTCStatement.{0}` | the same | none |

Inputs 1–7 are, in order, `Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV}`,
`Proposition48AuxiliaryParityNormalizationStatement.{uF}`,
`Proposition48AuxiliaryParityUntwistStatement.{uF, uV}`,
`Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV}`,
`Proposition48MackeyStepStatement.{uF}`, `Proposition48ExactStabilizerMackeyInheritanceStatement.{uF}`
and `Proposition48ExactStabilizerParityInheritanceStatement.{uF}`. The three new statements
have the same twenty inputs except input 10 and input 17, which in the second statement are
the forms with the supercuspidal descent B5, as in the published
`Proposition48ExactStabilizerMultiplicityReductionStatement`. The third statement has the
inputs of the first.

The new inputs and their modules:

- `RestrictedCyclicRegularInductionStatement` (module
  `Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement`): cyclic
  automorphic induction (Arthur–Clozel, Lemma III.6.4; Theorem III.4.2(e) in prime degree)
  along a Galois extension `E/F` of prime degree of a CM field `F`, for a cuspidal class
  over `E` with unitary central character that is supercuspidal at the single places above
  a pair `v₀ ≠ c(v₀)` of conjugate places, fixed by no nonidentity element of `Gal(E/F)`,
  with, for each such element, a conjugate whose supercuspidal component at the place
  above `v₀` is not isomorphic to that of the class, and that is a weak automorphic
  induction of a unitary Hecke character; it gives only the existence of the induced
  class.
- `RestrictedCyclicStableDescentStatement` (module
  `Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement`): cyclic descent
  (Arthur–Clozel, Lemma III.6.3; Theorem III.4.2(d) in prime degree) of a Galois-stable
  cuspidal class with unitary central character over a CM field of prime degree over a CM
  base, supercuspidal at the single places above a conjugate pair of places; it gives only
  the existence of a cuspidal descent of the same rank.
- `RestrictedTowerBaseChangeHeckeComponentStatement` (module
  `Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement`): B6
  for two unitary chains of successive weak base changes along the same tower of prime
  cyclic steps, in which each constituent at each level is supercuspidal at every place
  above the finite place `v`. Suppose the chains start at cuspidal realizations `S`, `S'`
  of the same rank with unitary central characters and end at unitary Hecke families whose
  multisets of local characters at the unique place `w` above `v` in the top field differ.
  Then the components of `S` and `S'` at `v`, if supercuspidal, are not isomorphic. In the
  distinctness application the difference between the two terminal families is
  `Proposition48Problem.not_sameFiniteComponentsAt` (module
  `HarrisProposition48ExactStabilizerDistinctnessReduction`).
- `Proposition48RestrictedCyclicPrimeBranchStatement` (module
  `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchStatement`):
  the published prime branch with B2r in the place of B2, without B3, and with the
  distinctness hypothesis `HasDistinctSupercuspidalMackeyComponents`, which compares only
  Mackey constituents supercuspidal above the auxiliary place and its conjugate.
- `Proposition48RestrictedCyclicDistinctnessStatement` (module
  `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicDistinctnessStatement`):
  from B6r, for a valid spaced problem whose problems of smaller induction degree all have
  solutions with complex-place parameters, `HasDistinctSupercuspidalMackeyComponents` over
  every intermediate field.
- `Proposition48RestrictedCyclicSingletonBranchStatement` and
  `Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement` (module
  `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicSingletonBranchStatement`):
  the two published singleton branches with B1r in the place of B1.

The Markdown of each of these modules says which unrestricted statement it restricts, where
it is applied and what is known there.

## How the inputs combine

The first published reduction is proved in
`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof.lean`
(`proposition48ExactStabilizerRestrictedMultiplicityReduction`), the second, the form with
B5, in `HarrisProposition48ExactStabilizerMultiplicityReductionProof.lean`
(`proposition48ExactStabilizerMultiplicityReduction`, which passes to the first); the
module of the third states it and does not prove it. The proof is a strong induction on the normal-closure degree `[L : E]` of the one-place
problems with (4.12) and both spacing clauses
(`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`):
rank one is input 1; otherwise the Mackey step (input 5) gives a prime cyclic step `D/E`
with one or `[D : E]` Mackey classes, each child is normalized, solved by the induction
hypothesis and untwisted (inputs 2, 3, 4, 6, 7), and the branch hypothesis closes the step.
There, in the numbering of the published list, the singleton branch is applied to inputs
11, 12, 13, 16 (B1), 18 (B5r), 21 and 22, and the prime branch to inputs 11, 12, 13,
14 (B2), 15 (B3), 17, 21 and 22 and to the conclusion of the published distinctness
statement (input 8), applied to inputs 19 (B6), 20 (III.4.2(c)) and 12 (rigidity). B3 and
III.4.2(c) occur in the published proof only as these arguments.

The new statements are meant for the same induction, with the induction hypothesis also
available in the branch step:

- the singleton branch (input 10) takes inputs 11, 12, 13, 15 (B1r), 17, 19 and 20;
- the prime branch (input 9) takes inputs 11, 12, 13, 14 (B2r), 16, 19 and 20 and the
  hypothesis `HasDistinctSupercuspidalMackeyComponents` at the step `D`;
- that hypothesis is the conclusion of the distinctness statement (input 8), applied to
  B6r (input 18), to the problem, its validity and spacing, and to the induction hypothesis
  of the induction (solutions with complex-place parameters of every valid spaced problem
  of smaller induction degree).

The regular orbit lift B3 is not an input: the new prime branch does not take it, and the
published proof of the prime branch, `proposition48ExactStabilizerMultiplicityPrimeBranch`
(module `HarrisProposition48ExactStabilizerMultiplicityPrimeBranchProof`), introduces it
without using it. Arthur–Clozel III.4.2(c) is not an input: in the published distinctness
statement it supplies weak base changes of the Mackey constituents along the prime cyclic
steps of a tower from `D` to `L`; in the new distinctness statement these weak base
changes are given by solutions of Mackey child problems of smaller induction degree, which
the induction hypothesis supplies (the variant of claim (2) of Remark 4.2 of the plan note
cited below). Rigidity is no longer an argument of the distinctness statement; it remains
an input, for the two branches.

## Where the conclusions are used

`Proposition48ExactStabilizerSpacedStatement` is the first premise of
`CandidateFiniteImageBaseChangeSpacedReductionStatement` (module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement`).
`Proposition48AuxiliaryExactStabilizerSpacedStatement` is the first premise of
`HenniartMonomialCyclicTransferExactStabilizerReductionStatement` (module
`Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerReductionStatement`).
A proof of a new reduction gives these conclusions from the twenty inputs.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), 177–210: Proposition 4.8, printed p. 201, its proof, printed
  pp. 201–203 (the induction on the cyclic tower, the case of one Mackey class and the case
  of `q` Mackey classes on p. 203), the auxiliary places on p. 200, and condition (4.12) in
  the proof of Lemma 4.7, printed p. 204. Registered `harris-1998-local-langlands`.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.1, printed p. 177, and §5.5, printed pp. 178–179 (Theorem 1.2 with
  multiplicity). Registered `henniart-2001-langlands-locale-gln-jtnb`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula* (1989), Chapter III: Theorem 4.2(c), (d), (e), printed p. 202; Lemmas 6.3
  and 6.4, printed p. 217. Registered `arthur-clozel-1989-base-change`.
- Operator note, *Formalizing the large external inputs of the local Langlands
  correspondence for GL_n* (16 November 2026), registered
  `operator-external-inputs-plan-2026-11-16`, file `external-inputs-plan.tex`: Remark 4.2,
  lines 859–894, the variant of claim (2), lines 884–886, and line 902 (solutions over every
  field of a tower are given by the same recursion).

The statements are derived: they are the Library's reductions of Proposition 4.8 with
their cyclic inputs in the restricted forms; the formulation with one-place problems,
exact stabilizers, spacing and complex-place parameters is internal to the Library.
