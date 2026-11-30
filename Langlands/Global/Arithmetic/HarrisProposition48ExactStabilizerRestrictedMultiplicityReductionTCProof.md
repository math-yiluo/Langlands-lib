# Proof of the totally complex restricted reduction of Harris's Proposition 4.8 with multiplicity

The theorem
`Langlands.Global.Harris.proposition48ExactStabilizerRestrictedMultiplicityReductionTC`
has exactly the type
`Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement.{uF, uV}` of
`Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`, for arbitrary
independent universes `uF` and `uV`. It consumes the published conjunction of
twenty-two inputs and concludes
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`, the conclusion of the
general form. It adds no premise and no axiom; the inspected axioms are `propext`,
`Classical.choice` and `Quot.sound`. It proves none of the inputs.

## The inputs

The conjunction is that of
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` with inputs 8,
9, 10, 12, 13 and 14–20 in their totally complex forms: (8)
`Proposition48ExactStabilizerDistinctnessTCStatement`, (9)
`Proposition48ExactStabilizerMultiplicityPrimeBranchTCStatement`, (10)
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement`, (12)
`CuspidalSpectralRigidityTCStatement`, (13) `Proposition48IsobaricInvarianceTCStatement`,
(14) `CyclicRegularInductionTCStatement`, (15) `CyclicRegularOrbitLiftTCStatement`, (16)
`CyclicStableDescentTCStatement`, (17) `CyclicWeakInductionSupercuspidalTCStatement`,
(18) `RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement`, (19)
`TowerBaseChangeHeckeComponentTCStatement` and (20)
`CyclicPrimeIsobaricBaseChangeTCStatement`. Inputs 1–7, 11
(`Harris1998Theorem12CuspidalMultiplicityStatement`), 21
(`RestrictedCyclicWeakBaseChangeComplexPlaceStatement`) and 22
(`CuspidalComplexParameterBridgeTCStatement`) are those of the general form.

## The proof

The proof is that of the general form, from module
`HarrisProposition48ExactStabilizerRestrictedMultiplicityReductionProof`, whose
Markdown describes the induction in detail. The twenty-two conjuncts are destructured.
The conclusion is obtained from `proposition48ExactStabilizerSpaced_of_hasParameterSolution`
(recovery of the four conclusions from a datum, which keeps the parameter solution's
`IsSolution` part and drops its parameters), applied to
`Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`.
That lemma is the strong induction on `Q.inductionDegree = [L : E]` over problems with
condition (4.12) and both spacing clauses: rank one by input 1 on the published
validity; otherwise input 5 gives the prime cyclic step and the children, and
`exists_parameterUntwistedSolution_of_spacedChild` treats each child with inputs 6, 2,
7, the induction hypothesis on the corrected child (which has the same fields, so the
same induction degree by `inductionDegree_withCharacters`, and keeps spacing), 3 and 4.
Inputs 1–7 are passed to the induction unchanged.

Only the branch hypothesis differs from the general form. It is discharged by cases on
the alternative `Nat.card (Q.MackeyIndex D) = 1 ∨ Nat.card (Q.MackeyIndex D) = [D : E]`:

* one Mackey class: the totally complex restricted singleton branch (input 10) applied
  to inputs 11, 12, 13, 16, 18, 21 and 22, then to `Q`, `D`, condition (4.12), the
  spacing of `Q`, the prime cyclic step, the cardinality and the child data;
* `[D : E]` Mackey classes: the totally complex prime branch (input 9) applied to
  inputs 11, 12, 13, 14, 15, 17, 21 and 22, then to the same data, with the
  distinctness of Mackey components given by the totally complex distinctness
  statement (input 8) applied to inputs 19, 20 and 12, then to `Q`, `D`, condition
  (4.12), the prime cyclic step and the cardinality.

All twenty-two inputs are used.

## Provenance

As for the general form: the organizational reduction for M. Harris, *The local
Langlands conjecture for GL(n) over a p-adic field, n < p*, Invent. Math. 134 (1998),
177–210 (`harris-1998-local-langlands`), Proposition 4.8 (printed p.201) and its proof
(printed pp.201–203), condition (4.12) in the proof of Lemma 4.7 (printed p.204), with
Theorem 1.2 with multiplicity of G. Henniart, *Sur la conjecture de Langlands locale
pour GL_n*, J. Théor. Nombres Bordeaux 13 (2001)
(`henniart-2001-langlands-locale-gln-jtnb`), §5.5 (printed pp.178–179). The totally
complex forms of the inputs are internal interfaces of the Library.
