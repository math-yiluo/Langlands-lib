# Proof that the restricted multiplicity inputs imply the one-place spaced Proposition 4.8

The theorem
`Langlands.Global.Harris.proposition48AuxiliaryExactStabilizerSpacedRestrictedReduction`
has exactly the type
`Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement.{uF, uV}` of
`Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`,
for arbitrary independent universes `uF` and `uV`. It consumes the twenty-two-input premise
of the published `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` and
concludes `Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}`: every
`Q : Proposition48Problem.{uF}` with condition (4.12)
(`Q.IsAuxiliaryExactStabilizerValid`) and the two spacing clauses (`Q.IsSpaced`) has
`Q.HasSolution.{uF, uV}`. It adds no premise and no axiom; the inspected axioms are
`propext`, `Classical.choice` and `Quot.sound`. None of the twenty-two inputs is proved
here, so the theorem does not by itself prove Harris's Proposition 4.8.

## Proof

The module imports `HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`
and uses its induction
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`.
That theorem takes inputs 1–7 of the premise and a branch hypothesis `hBranch`, and proves
that every problem with condition (4.12) and both spacing clauses has
`HasParameterSolution`: a cuspidal class `c` with `IsSolution c` and the complex-place
parameters of the representation induced from `ξ`.

Given the premise `h`, a problem `Q`, its condition (4.12) `hQ` and its spacing `hQs`, the
proof destructures `h` into its twenty-two conjuncts, numbered in order below, and proves
`Q.HasParameterSolution.{uF, uV}` by applying the induction to inputs 1–7, a branch
hypothesis, `Q`, `hQ` and `hQs`. It then forgets the parameters: from
`⟨r, c, hc, -⟩` it returns `⟨r, c, hc⟩`, which is `Q.HasSolution.{uF, uV}`.

The branch hypothesis is discharged as in the published
`proposition48ExactStabilizerRestrictedMultiplicityReduction`. For a problem `P` with
condition (4.12) and spacing, a prime cyclic step `D` (`P.IsPrimeCyclicStep D`), the
alternative `Nat.card (P.MackeyIndex D) = 1 ∨ Nat.card (P.MackeyIndex D) = [D : E]`, and,
for every `a : L ≃ₐ[E] L` (an element of `Gal(L/E)` that represents a Mackey double coset),
a child of `P` along `D` and `a` of smaller induction degree with its normalized, untwisted
solution and complex-place parameters, the proof splits on the alternative:

* `Nat.card (P.MackeyIndex D) = 1`: input 10 (the restricted singleton branch with
  multiplicity) applied to inputs 11, 12, 13, 16, 18, 21 and 22, then to `P`, `D`, the two
  hypotheses on `P`, the prime cyclic step, the cardinality and the child data;
* `Nat.card (P.MackeyIndex D) = [D : E]`: input 9 (the prime branch with multiplicity)
  applied to inputs 11, 12, 13, 14, 15, 17, 21 and 22, then to the same data, with the
  distinctness of the Mackey components between the cardinality and the child data. That
  distinctness is input 8 applied to inputs 19, 20 and 12, then to `P`, `D`, condition
  (4.12), the prime cyclic step and the cardinality.

All twenty-two inputs are used.

## The induction

The paired Markdown of `HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`
describes the induction in full. In short, it is a strong induction on the normal-closure
degree `Q.inductionDegree = [L : E]`:

* if `[E' : E] = 1`, input 1 (rank one with complex-place parameters) gives a parameter
  solution;
* otherwise input 5 (the Mackey step) gives a prime cyclic step `D`, the alternative above,
  and for every `a : L ≃ₐ[E] L` a child of smaller induction degree, valid at the parent's
  parity. For each child, input 6 gives condition (4.12) for the child, input 2 a parity
  normalization and input 7 condition (4.12) for the corrected child; the spacing clauses
  pass to the child and to the corrected child, which has the child's induction degree.
  The induction hypothesis solves the corrected child with parameters, input 3 untwists the
  solution and input 4 transports its parameters. The branch hypothesis then concludes.

## Provenance

This is the reduction described in the paired Markdown of
`HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`, for M. Harris,
*The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*, Invent. Math.
134 (1998), Proposition 4.8 and its proof, printed pp. 201–203, with condition (4.12) from
the proof of Lemma 4.7, printed p. 204 (`harris-1998-local-langlands`). Input 11 is Harris's
Theorem 1.2 (printed p. 185) in the form with a positive multiplicity stated by
G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
Bordeaux 13 (2001), §5.5, printed pp. 178–179 (`henniart-2001-langlands-locale-gln-jtnb`).
The one-place organization, the parity normalization, the untwisting, the parameter
predicates and the spacing clauses are internal interfaces of the statements, not claims
attributed to Harris or Henniart.
