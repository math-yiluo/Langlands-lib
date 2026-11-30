# Proof of the restricted reduction of Harris's Proposition 4.8 with multiplicity

The theorem
`Langlands.Global.Harris.proposition48ExactStabilizerRestrictedMultiplicityReduction`
has exactly the type
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement.{uF, uV}` of
`Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`, for arbitrary
independent universes `uF` and `uV`. It consumes the published conjunction of
twenty-two inputs and concludes
`Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`: Harris's
Proposition 4.8 under condition (4.12), for data with even real degree and weights at
distance at least two. It adds no premise and no axiom; the inspected axioms are
`propext`, `Classical.choice` and `Quot.sound`. It proves none of the twenty-two
inputs, which remain hypotheses, so it does not by itself prove Proposition 4.8.

The proof follows the proof of the general-position reduction
`proposition48Reduction` (module `HarrisProposition48ReductionProof`), and reuses its
lemma `Proposition48Problem.inductionDegree_withCharacters`. It differs in three
points: the problems satisfy condition (4.12) (`IsAuxiliaryExactStabilizerValid`)
instead of general position, they satisfy the two clauses of
`Proposition48Problem.IsSpaced`, and the induction proves `HasParameterSolution`
(solutions with the complex-place parameters of the induced representation) instead
of `HasSolution`.

## Declarations of the module

All are in namespace `Langlands.Global.Harris`.

* `Proposition48Problem.exists_parameterUntwistedSolution_of_spacedChild`: the child
  step described below.
* `Proposition48Problem.hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced`:
  the induction, for an abstract branch hypothesis `hBranch`.
* `proposition48ExactStabilizerSpaced_of_hasParameterSolution`: recovery of
  `Proposition48ExactStabilizerSpacedStatement` from the one-place result.
* `proposition48ExactStabilizerRestrictedMultiplicityReduction`: the exact target.

## The inputs

In the order of the conjunction, the inputs are: (1)
`Proposition48ExactStabilizerAuxiliaryRankOneStatement`, (2)
`Proposition48AuxiliaryParityNormalizationStatement`, (3)
`Proposition48AuxiliaryParityUntwistStatement`, (4)
`Proposition48ExactStabilizerParameterUntwistStatement`, (5)
`Proposition48MackeyStepStatement`, (6)
`Proposition48ExactStabilizerMackeyInheritanceStatement`, (7)
`Proposition48ExactStabilizerParityInheritanceStatement`, (8)
`Proposition48ExactStabilizerDistinctnessStatement`, (9)
`Proposition48ExactStabilizerMultiplicityPrimeBranchStatement`, (10)
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement`, (11)
`Harris1998Theorem12CuspidalMultiplicityStatement` (Harris's Theorem 1.2 with
multiplicity, in Henniart's form), (12) `CuspidalSpectralRigidityStatement`, (13)
`Proposition48IsobaricInvarianceStatement`, (14) `CyclicRegularInductionStatement`
(B2), (15) `CyclicRegularOrbitLiftStatement` (B3), (16) `CyclicStableDescentStatement`
(B1), (17) `CyclicWeakInductionSupercuspidalStatement` (B4), (18)
`RestrictedCyclicWeakBaseChangeSupercuspidalStatement` (B5r), (19)
`TowerBaseChangeHeckeComponentStatement` (B6), (20)
`CyclicPrimeIsobaricBaseChangeStatement` (Arthur–Clozel III.4.2(c)), (21)
`RestrictedCyclicWeakBaseChangeComplexPlaceStatement` (restricted B7) and (22)
`CuspidalComplexParameterBridgeTCStatement` (the archimedean bridge). Inputs 1–7 are
used in the induction, input 8 and the branches 9 and 10 in the branch hypothesis,
and inputs 11–22 as premises of 8, 9 and 10. All twenty-two are used.

## The well-founded measure

`hasParameterSolution_of_isAuxiliaryExactStabilizerValid_of_isSpaced` proves that
every `Q : Proposition48Problem.{uF}` with `Q.IsAuxiliaryExactStabilizerValid` and
`Q.IsSpaced` has `Q.HasParameterSolution.{uF, uV}`. The proof first generalizes to
`∀ n Q, Q.inductionDegree = n → Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced →
Q.HasParameterSolution` and runs strong induction on the natural number `n`
(`Nat.strong_induction_on`). The measure is therefore
`Q.inductionDegree = [L : E]`, the degree of the normal closure, not the rank
`[E' : E]`. After substituting `n`, the induction hypothesis is used in the form:
every problem `R` with `R.inductionDegree < Q.inductionDegree`, condition (4.12) and
both spacing clauses has a parameter solution.

## The rank case split

Since `E'` is a nonzero finite-dimensional `E`-vector space, `0 < [E' : E]` by
`Module.finrank_pos`. The proof splits on `1 < [E' : E]` or `[E' : E] ≤ 1`.

* If `[E' : E] ≤ 1`, then `[E' : E] = 1`. Input 1 needs only the published one-place
  validity, which `IsAuxiliaryExactStabilizerValid.isAuxiliaryValid` (module
  `HarrisProposition48ExactStabilizerData`) gives, and returns
  `Q.HasParameterSolution`.
* If `1 < [E' : E]`, input 5, applied to the published validity, gives an
  intermediate field `D` with `Q.IsPrimeCyclicStep D`, the alternative
  `Nat.card (Q.MackeyIndex D) = 1 ∨ Nat.card (Q.MackeyIndex D) = [D : E]`, and for
  every `a : L ≃ₐ[E] L` a child `R` with `Q.IsAuxiliaryMackeyChild D a R`, the
  published one-place validity at the parent's parity `[E' : E] - 1`, rank
  `[R.E' : R.E] = Q.mackeyRank D a` and `R.inductionDegree < Q.inductionDegree`. The
  branch hypothesis is applied to `Q`, `D`, condition (4.12) and the spacing of `Q`,
  the prime cyclic step, the alternative, and the child data produced for each `a` by
  `exists_parameterUntwistedSolution_of_spacedChild`.

## Each child

`exists_parameterUntwistedSolution_of_spacedChild` takes inputs 2, 3, 4, 6 and 7, the
induction hypothesis, a parent `Q` with condition (4.12) and spacing, and one child
`R` with the four properties above.

1. Input 6 upgrades the child's published validity at the parity `[E' : E] - 1` to
   `R.IsAuxiliaryExactStabilizerValidAtParity ([E' : E] - 1)`, from the parent's
   condition (4.12) and the child relation.
2. The child is spaced by `Proposition48Problem.IsSpaced.of_auxiliaryMackeyChild`
   (module `HarrisProposition48SpacedInheritance`): its base field is a copy of `D`,
   which contains `E`, and its character is the Mackey character carried to it.
3. Input 2 at that parity gives `ν : HeckeCharacter R.E` and `χs` with
   `R.IsAuxiliaryParityNormalization ([E' : E] - 1) ν χs`. Input 7, applied to the
   upgraded validity and this normalization, gives condition (4.12) of the corrected
   problem `R.withCharacters (R.correctedCharacter ν) χs χs` at its own rank parity.
4. The corrected problem is spaced by `IsSpaced.withCorrectedCharacter` (module
   `HarrisProposition48SpacedData`): the base field is unchanged and the corrected
   character `ξ · (ν ∘ N)` is a norm twist of `ξ`.
5. `withCharacters` keeps the induction degree: it is the structure update
   `{ R with ξ, χ, χs }`, which changes only the three characters and keeps the fields
   `E` and `L` with their instances, and `inductionDegree` is
   `Module.finrank R.E R.L`. So `inductionDegree_withCharacters` holds by `rfl`, and
   the corrected problem has induction degree smaller than that of `Q`.
6. The induction hypothesis gives `r`, a cuspidal class `c` with
   `(R.withCharacters (R.correctedCharacter ν) χs χs).IsSolution c`, and the induced
   complex-place parameters of `c` for the corrected problem.
7. Input 3 gives actual realizations `S` and `T` with `T.isoClass = c` and
   `R.IsUntwistedSolution ν S T`. After substituting `c`, input 4 transports the
   parameters: `R.HasInducedComplexPlaceParameters S.isoClass`.

The lemma returns `ν, χs, r, S, T` with the child relation, condition (4.12) at the
parent's parity, the rank, the degree inequality, the normalization, the untwisted
solution and the parameters of `S`: the existential premise shared by the two
exact-stabilizer branches with multiplicity.

## The branches

In `proposition48ExactStabilizerRestrictedMultiplicityReduction` the twenty-two
conjuncts are destructured and the branch hypothesis is discharged by cases on the
alternative:

* `Nat.card (Q.MackeyIndex D) = 1`: input 10 applied to inputs 11, 12, 13, 16 (B1),
  18 (B5r), 21 and 22, then to `Q`, `D`, condition (4.12), the spacing of `Q`, the
  prime cyclic step, the cardinality and the child data.
* `Nat.card (Q.MackeyIndex D) = [D : E]`: input 9 applied to inputs 11, 12, 13, 14
  (B2), 15 (B3), 17 (B4), 21 and 22, then to the same data, with distinctness of the
  Mackey components between the cardinality and the child data. Distinctness is input
  8 applied to inputs 19 (B6), 20 (III.4.2(c)) and 12, then to `Q`, `D`, condition
  (4.12), the prime cyclic step and the cardinality.

## Recovery of the four conclusions

`proposition48ExactStabilizerSpaced_of_hasParameterSolution` turns the one-place
result into `Proposition48ExactStabilizerSpacedStatement.{uF, 0, 0, 0, uV}`. Given
fields `E`, `E'`, `L : Type`, a normalized reciprocity family and
`IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ`, the proof destructures
the datum into `IsProposition48ExactStabilizerDatum` and the two clauses
`HasEvenRealDegree E` and `IsRelativelySpaced E ξ`. The scalar-tower conjunct
supplies the scalar-tower instance of `Proposition48Problem`, and the data are placed
unchanged in a problem `Q`. Its one-place condition (4.12) is assembled from the
datum: normalized reciprocity, the split imaginary quadratic field, the scalar tower,
the normal closure, `p ∈ Ps.v`, compatibility of `Ps`, the unique places above
`Ps.v` and its conjugate, the exact stabilizer of `χs`, algebraicity at parity
`[E' : E] - 1`, relative regularity, conjugate inversion and the component `χs` at
`Ps`. The conditions on the primary place `P` and the two place inequalities are
discarded. `Q.IsSpaced` is the pair of the two spacing clauses.

The one-place result gives `r` and a class `c` with `Q.IsSolution c` and the induced
parameters; the parameters are dropped. `Q.IsSolution c` is by definition the four
conclusions: `c` is a weak automorphic induction of `ξ` (at universes `0, 0, uV`), is
regular algebraic, is conjugate self-dual and has a supercuspidal component at the
auxiliary place `Ps.v`. They are returned unchanged.

## Provenance

This is the organizational reduction sketched in the Markdown of
`Proposition48ExactStabilizerReductionStatement` ("Why it should hold") and in
Section 3 of the Markdown of
`HarrisProposition48ExactStabilizerRestrictedDescentStatement`, with the changes of
`HarrisProposition48MultiplicityStatement`: Theorem 1.2 with multiplicity and the
branches with multiplicity as inputs, and the spacing clauses carried through the
induction. The source is M. Harris, *The local Langlands conjecture for GL(n) over a
p-adic field, n < p*, Invent. Math. 134 (1998), 177–210
(`harris-1998-local-langlands`), Proposition 4.8 (printed p.201) and its proof
(printed pp.201–203), with condition (4.12) from the proof of Lemma 4.7 (printed
p.204); Theorem 1.2 with multiplicity is that of G. Henniart, *Sur la conjecture de
Langlands locale pour GL_n*, J. Théor. Nombres Bordeaux 13 (2001)
(`henniart-2001-langlands-locale-gln-jtnb`), §5.5 (printed pp.178–179), applied in the
descent step of §§5.10–5.12 (printed pp.180–182). The one-place organization, the
parity normalization, the untwisting, the parameter predicates and the spacing
clauses are internal interfaces of the statements, not claims attributed to Harris or
Henniart. Nothing about Theorem 1.2 or the cyclic base change inputs is proved here.

The induction takes the branch as a hypothesis, not inputs 8, 9 and 10 themselves,
so that the same induction and recovery also serve the totally complex form
`Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement`, whose
distinctness statement and branches have totally complex foundational premises. This
module does not prove that form.
