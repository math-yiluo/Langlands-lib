# Proofs of the reductions of Proposition 4.8 with the restricted cyclic inputs

Module `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicReductionProof`,
namespace `Langlands.Global.Harris`.

## Results

The module proves the three statements of the module
`HarrisProposition48RestrictedCyclicReductionStatement` for arbitrary universes `uF`, `uV`.

- `proposition48RestrictedCyclicReduction : Proposition48RestrictedCyclicReductionStatement.{uF, uV}`
- `proposition48RestrictedCyclicSupercuspidalDescentReduction :
  Proposition48RestrictedCyclicSupercuspidalDescentReductionStatement.{uF, uV}`
- `proposition48AuxiliaryRestrictedCyclicReduction :
  Proposition48AuxiliaryRestrictedCyclicReductionStatement.{uF, uV}`

Each statement takes twenty inputs. The first two imply
`Proposition48ExactStabilizerSpacedStatement`, the form of Harris (1998), Proposition
4.8, with condition (4.12), even real degree and weights at distance at least two.
The third gives `Proposition48AuxiliaryExactStabilizerSpacedStatement` for the
one-place problems. The reductions use restricted regular cyclic induction,
restricted cyclic stable descent and the restricted tower comparison of Hecke
components. Their branch hypotheses and the distinctness hypothesis are stated in
`HarrisProposition48RestrictedCyclicPrimeBranchStatement`,
`HarrisProposition48RestrictedCyclicSingletonBranchStatement` and
`HarrisProposition48RestrictedCyclicDistinctnessStatement`.

The common lemma
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced_of_inductiveBranch`
handles the one-place induction on the normal-closure degree `[L : E]`. It takes the
first seven inputs (rank one with complex-place parameters, parity normalization,
parity untwist, parameter untwist, the Mackey step and the two inheritance
statements) and a branch hypothesis `hBranch`. At each prime cyclic step `D` with
one or `[D : E]` Mackey classes, `hBranch` receives untwisted solutions with induced
complex-place parameters of all Mackey children at `D`. It also receives the
induction hypothesis giving a solution with parameters for every valid spaced
problem of smaller induction degree.

## The proofs

The lemma is the proof of the Library's
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`
(module `HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`) with
the induction hypothesis `ih'` passed to `hBranch`. The proof is a strong induction
on `Q.inductionDegree`. If `[E' : E] ≤ 1`, the rank-one input gives the solution. Otherwise
the Mackey step gives a prime cyclic step `D` with one or `[D : E]` Mackey classes and for
every `a` a child problem of smaller degree, valid at the parity of `Q`.
`Proposition48Problem.exists_parameterUntwistedSolution_of_spacedChild` (same module)
normalizes each child to its own parity, solves the corrected child by `ih'` and untwists
the solution. The branch hypothesis then gives the solution for `Q`.

The three theorems apply this lemma with the singleton branch in the case of one
Mackey class. This branch takes Theorem 1.2 with multiplicity, rigidity, isobaric
invariance, restricted cyclic stable descent, supercuspidal descent, restricted B7
and the parameter bridge. The first and third theorems use the branch for B5r, and
the second uses the branch for B5.

In the case of `[D : E]` Mackey classes, the prime branch takes Theorem 1.2 with
multiplicity, rigidity, isobaric invariance, restricted regular cyclic induction,
supercuspidality of cyclic weak induction, restricted B7 and the parameter bridge.
It also takes `Q.HasDistinctSupercuspidalMackeyComponents D`, which the distinctness
statement gives from restricted B6, validity, spacing and `ih'`. The solutions of
smaller problems supply weak base changes along the tower in the distinctness
argument, eliminating Arthur–Clozel III.4.2(c) from the reduction.

The first two theorems pass from `HasParameterSolution` to the conclusion over data by
the Library's `proposition48ExactStabilizerSpaced_of_hasParameterSolution` (same module as
above). The third keeps the first component of `HasParameterSolution`, which is
`Q.HasSolution`.

## Sources

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998), Proposition 4.8, printed p. 201, and its proof, printed
pp. 201–203 (registered `harris-1998-local-langlands`). For the spacing variant see
claim (2) of Remark 4.2 of *Formalizing the large external inputs of the local
Langlands correspondence for GL_n* (16 November 2026, registered
`operator-external-inputs-plan-2026-11-16`, file `external-inputs-plan.tex`, lines
884–886 and 902).
