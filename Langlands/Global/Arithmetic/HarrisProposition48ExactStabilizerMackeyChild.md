# Exact-stabilizer Mackey children for an arbitrary prime step

Module `Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMackeyChild`, namespace
`Langlands.Global.Harris`. All results are at an arbitrary local field universe `uF`.

In the induction of Harris 1998, Proposition 4.8, a problem `Q` over `E` with inducing field
`E'` and normal closure `L` is reduced to the Mackey children over an intermediate field `D`
of `L/E` of prime degree. The Library's `proposition48MackeyStep` (module
`HarrisProposition48MackeyStepProof`) constructs the children for the field `D` read off from
the local tower of the auxiliary general-position witness. This module constructs, under
Harris's condition (4.12), a child for every intermediate field `D` of prime degree over `E`
and every automorphism `a`, and solves it with the one-place spaced form of Proposition 4.8.

## Results

- `Proposition48Problem.stageField Q hP D`: the image of the completion of `D` at the
  auxiliary place, a subfield of the algebraic closure of the local base, under the
  identifications of the compatible place datum `Q.Ps`. `stageField_le` places it in the
  Galois closure of the local inducing field. `completedStage` is the same field as a finite
  extension of the local base. `mem_completedStage` characterizes membership through the
  completion of `D`.
- `Proposition48Problem.exists_auxiliaryExactStabilizerMackeyChild`: let `Q` satisfy the
  one-place exact-stabilizer hypotheses at parity `b`
  (`IsAuxiliaryExactStabilizerValidAtParity b`), let `D` be an intermediate field of `L/E`
  of prime degree over `E`, and let `a` be an `E`-automorphism of `L`. Then there is a
  problem `R` that is an auxiliary Mackey child of `Q` at `D` and `a`
  (`IsAuxiliaryMackeyChild`), satisfies the same hypotheses at parity `b`, has rank the
  Mackey rank `Q.mackeyRank D a`, and has smaller induction degree.
- `Proposition48Problem.exists_auxiliaryMackeyChild_weakInduction`: under
  `Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}`, if `Q` moreover satisfies
  the spacing conditions (`IsSpaced`), then for the same `D` and `a` there is an auxiliary
  Mackey child `R` and a cuspidal realization `S` over `R.E = D` whose class is a weak
  automorphic induction of `R.ξ` (`IsWeakAutomorphicInductionOf.{0, 0, uV}`).

## Proof of the child construction

The completed base of the child is `completedStage Q hP D`, assembled into
`MackeyChild.CompletedBase.of_tower`. A local Weil element `g` lifting `a` is obtained from
the decomposition isomorphism at the unique place above the auxiliary place and the density
of the local Weil group in the absolute Galois group (`exists_compatibleWeilLift`). Its
conjugate of the local inducing field gives the local inducing field of the child
(`parentInducingField_eq`), and `mackeyFieldCharacter` gives its auxiliary character `η`
with the component condition `place_hasComponent`. A normalized reciprocity family for the
completed base comes from `commonClosureReciprocityExistence`.

The child needs an auxiliary general-position witness. The parent's exact Weil stabilizer
is equivalent to a global condition on the finite component of `Q.ξ` on norms of units
(`PlaceDatum.exactWeilStabilizer_iff_global`). The private lemma `mackeyGlobalStabilizer`
transports this condition to the child's character, the norm pullback of the parent
character conjugated by `a`. The same equivalence for the child then gives the child's exact
Weil stabilizer, and `generalPositionOfExactStabilizer` turns it into general position. The
Library's `exists_auxiliaryMackeyChild` (module `HarrisProposition48MackeyChildProblem`)
assembles the child with auxiliary validity at parity `b`, and
`proposition48ExactStabilizerMackeyInheritance` upgrades it to exact-stabilizer validity.

The private lemmas `globalUnitComponent_comap`, `mackeyUnitComponent`, `normUnits_tower` and
`mackeyGlobalStabilizer` repeat the private lemmas of the same names in
`HarrisProposition48ExactStabilizerMackeyProof`; `exists_compatibleWeilLift` repeats the
private lemma of that name in `HarrisProposition48MackeyStepProof`.

## Proof of the solution of a child

Take the child `R` of the previous result. Spacing passes to auxiliary Mackey children
(`IsSpaced.of_auxiliaryMackeyChild`). `proposition48AuxiliaryParityNormalization` corrects
`R` by a Hecke character `ν` to the rank parity of its own induction, and
`proposition48ExactStabilizerParityInheritance` keeps exact-stabilizer validity for the
corrected problem, which stays spaced (`IsSpaced.withCorrectedCharacter`). The hypothesis
`Proposition48AuxiliaryExactStabilizerSpacedStatement` solves the corrected problem, and
`proposition48AuxiliaryParityUntwist` untwists the solution to a cuspidal realization whose
class is a weak automorphic induction of `R.ξ`.

## Source

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998): Proposition 4.8 and its proof, printed pp. 201–203, where the
induction hypothesis is applied to the Mackey constituents `I(a, i, ξ)`; condition (4.12) in
the proof of Lemma 4.7, p. 204. Registered `harris-1998-local-langlands`. The module proves
the child construction for every prime step `D`, which the source carries out along one
tower; it does not prove Proposition 4.8.
