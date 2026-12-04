# The exact-stabilizer singleton branch with multiplicity and B5

`Langlands.Global.Harris.proposition48ExactStabilizerMultiplicitySingletonBranch`
proves `Proposition48ExactStabilizerMultiplicitySingletonBranchStatement.{uF, uV}`
at independent universes `uF` for the local fields in `Proposition48Problem` and
`uV` for the representation carriers.
[Statement](HarrisProposition48MultiplicityStatement.md)

The proof introduces the seven branch premises. It applies
`Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_of_cyclicWeakBaseChangeSupercuspidal`
to the fifth premise `CyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}`
(B5), obtaining `RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV}`
(B5r). It supplies B5r in the fifth slot of
`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranch.{uF, uV}` and
passes the other six premises directly. The resulting implication takes the
problem and child data to `Q.HasParameterSolution.{uF, uV}`.
[B5 to B5r](HarrisProposition48ExactStabilizerMultiplicityReductionProof.md)
[Restricted branch](HarrisProposition48ExactStabilizerRestrictedMultiplicitySingletonBranchProof.md)

The branch is the singleton case of Harris, *The local Langlands conjecture
for GL(n) over a p-adic field, n < p*, Invent. Math. 134 (1998), Proposition 4.8,
printed pp. 202–203, under condition (4.12) on p. 204. The registered source
`harris-1998-local-langlands` has SHA-256
`7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
B5 is the single-place descent in the registered
`operator-external-inputs-plan-2026-11-16`, `external-inputs-plan.tex`,
§2.2 (line 196) and §4.8 (Remark 4.2, claim (3) and its singleton application).
The TeX file has SHA-256
`816bb31b7194dea7eb38a661bf53ae670c17a2ec0bd7d1e7e4bcfa2c94aad03a`.
