# The restricted reduction of Harris's Proposition 4.8 under condition (4.12)

In namespace `Langlands.Global.Harris`, the theorems
`proposition48ExactStabilizerRestrictedReduction` and
`proposition48ExactStabilizerRestrictedReductionTC` prove the propositions
`Proposition48ExactStabilizerRestrictedReductionStatement.{uF, uV}` and
`Proposition48ExactStabilizerRestrictedReductionTCStatement.{uF, uV}`.
Each takes its published conjunction of twenty-two inputs, including
`Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalStatement`, and
concludes `Proposition48ExactStabilizerStatement.{uF, 0, 0, 0, uV}`.

The two proofs share a strong induction on `Proposition48Problem.inductionDegree`,
the normal-closure degree `[L : E]`. In rank one the parameter rank-one input
applies to the one-place validity furnished by
`IsAuxiliaryExactStabilizerValid.isAuxiliaryValid`. In higher rank the Mackey
input gives a prime cyclic subfield and child problems with smaller induction
degree. Mackey inheritance gives each child condition (4.12) at the inherited
parity. The normalization input supplies a correction character, and parity
inheritance gives exact-stabilizer validity for the corrected child.
`Proposition48Problem.inductionDegree_withCharacters` keeps its normal-closure
degree, so the induction hypothesis provides a solution with the child's
complex-place parameters. The parity untwist gives an actual realization of the
solution for the original character. The parameter untwist transports the
complex-place parameters to that realization.

For one Mackey class the restricted singleton branch uses stable descent and
the restricted supercuspidal descent B5r. For `[D : E]` classes the distinctness
input uses B6, Arthur–Clozel III.4.2(c), and spectral rigidity. The prime branch
uses the distinctness result, regular induction B2, orbit lift B3, and weak
induction B4. The branch inputs also receive Theorem 1.2, spectral rigidity,
isobaric invariance, the restricted complex-place compatibility, and the
archimedean parameter bridge. Each theorem uses the field scope of the inputs
in its own statement.

The final step packages the original datum as a `Proposition48Problem`. Its
auxiliary place and exact stabilizer give `IsAuxiliaryExactStabilizerValid`.
The cuspidal class in the resulting `HasParameterSolution` satisfies
`IsSolution`, which gives weak induction of the original character, regular
algebraicity, conjugate self-duality, and the auxiliary supercuspidal component.

The induction and the two Mackey cases come from M. Harris, *The local Langlands
conjecture for GL(n) over a p-adic field, n < p*, Invent. Math. 134 (1998),
177–210 (`harris-1998-local-langlands`), Proposition 4.8 and its proof on printed
pp. 201–203. Condition (4.12) comes from the proof of Lemma 4.7 on printed
p. 204. The one-place organization, parity correction, and parameter predicates
are the Library's formulation of the reduction.
