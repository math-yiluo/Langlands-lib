# Proof that the totally complex restricted multiplicity inputs imply the one-place spaced Proposition 4.8

The theorem
`Langlands.Global.Harris.proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTC`
has exactly the type
`Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement.{uF, uV}` of
`Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`,
for arbitrary independent universes `uF` and `uV`. It consumes the twenty-two-input premise
of the published `Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement`
and concludes `Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}`: every
`Q : Proposition48Problem.{uF}` with condition (4.12)
(`Q.IsAuxiliaryExactStabilizerValid`) and the two spacing clauses (`Q.IsSpaced`) has
`Q.HasSolution.{uF, uV}`. It adds no premise and no axiom; the inspected axioms are
`propext`, `Classical.choice` and `Quot.sound`. None of the twenty-two inputs is proved
here, so the theorem does not by itself prove Harris's Proposition 4.8.

## Proof

The branch hypothesis is discharged as in the published
`proposition48ExactStabilizerRestrictedMultiplicityReductionTC`. The module
imports `HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof` and uses
its induction
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`,
which takes inputs 1–7 and a branch hypothesis and proves that every problem with condition
(4.12) and both spacing clauses has `HasParameterSolution` (a solution with the
complex-place parameters of the induced representation). The paired Markdown of that module
describes the strong induction on `Q.inductionDegree = [L : E]`.

Given the premise `h`, a problem `Q`, its condition (4.12) `hQ` and its spacing `hQs`, the
proof destructures `h` into its twenty-two conjuncts, numbered in order below, and proves
`Q.HasParameterSolution.{uF, uV}` by applying the induction to inputs 1–7, the branch
hypothesis below, `Q`, `hQ` and `hQs`. Inputs 1–7 (rank one, parity normalization, parity
untwist, parameter untwist, the Mackey step and the two inheritance statements for (4.12))
are the same as in the premise of the general form
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement`. The proof then forgets the parameters: from
`⟨r, c, hc, -⟩` it returns `⟨r, c, hc⟩`, which is `Q.HasSolution.{uF, uV}`.

For a problem `P` with condition (4.12) and spacing, a prime cyclic step `D`, the
alternative `Nat.card (P.MackeyIndex D) = 1 ∨ Nat.card (P.MackeyIndex D) = [D : E]`, and,
for every `a : L ≃ₐ[E] L` (an element of `Gal(L/E)` that represents a Mackey double coset),
a child of `P` along `D` and `a` of smaller induction degree with its normalized, untwisted
solution and complex-place parameters, the branch hypothesis is discharged with the totally
complex inputs in the same positions:

* `Nat.card (P.MackeyIndex D) = 1`: input 10,
  `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement`, applied to
  inputs 11, 12, 13, 16, 18, 21 and 22, then to `P`, `D`, the two hypotheses on `P`, the
  prime cyclic step, the cardinality and the child data;
* `Nat.card (P.MackeyIndex D) = [D : E]`: input 9,
  `Proposition48ExactStabilizerMultiplicityPrimeBranchTCStatement`, applied to inputs 11,
  12, 13, 14, 15, 17, 21 and 22, then to the same data, with the distinctness of the Mackey
  components between the cardinality and the child data. That distinctness is input 8,
  `Proposition48ExactStabilizerDistinctnessTCStatement`, applied to inputs 19, 20 and 12,
  then to `P`, `D`, condition (4.12), the prime cyclic step and the cardinality.

Inputs 12–20 are the `TC` forms of spectral rigidity, isobaric invariance, the cyclic
regular induction, orbit lift, stable descent and weak induction supercuspidality inputs,
the restricted supercuspidal weak base change, the tower comparison of Hecke components and
the prime cyclic isobaric base change; inputs 11, 21 and 22 are as in the general premise.
All twenty-two inputs are used.

## Provenance

This is the reduction described in the paired Markdown of
`HarrisProposition48AuxiliaryExactStabilizerSpacedReductionStatement`, for M. Harris,
*The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*, Invent. Math.
134 (1998), Proposition 4.8 and its proof, printed pp. 201–203, with condition (4.12) from
the proof of Lemma 4.7, printed p. 204 (`harris-1998-local-langlands`). Input 11 is Harris's Theorem 1.2 (printed p. 185) in the
form with a positive multiplicity stated by G. Henniart, *Sur la conjecture de Langlands
locale pour `GL_n`*, J. Théor. Nombres Bordeaux 13 (2001), §5.5, printed pp. 178–179
(`henniart-2001-langlands-locale-gln-jtnb`). The one-place organization, the parity
normalization, the untwisting, the parameter predicates and the spacing clauses are
internal interfaces of the statements, not claims attributed to Harris or Henniart.
