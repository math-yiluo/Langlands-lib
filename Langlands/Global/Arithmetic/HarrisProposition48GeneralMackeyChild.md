# Exact-stabilizer Mackey children at an arbitrary proper intermediate field

Module `Langlands.Global.Arithmetic.HarrisProposition48GeneralMackeyChild`, namespace
`Langlands.Global.Harris`. All results are at an arbitrary local field universe `uF`.

In the induction of Harris 1998, Proposition 4.8, a problem `Q` over `E` with inducing field
`E'` and normal closure `L` is reduced to Mackey children over an intermediate field `D` of
`L/E`. The Library's `MackeyChild.CompletedBase.exists_auxiliaryMackeyChild` (module
`HarrisProposition48MackeyChildProblem`) and
`Proposition48Problem.exists_auxiliaryExactStabilizerMackeyChild` (module
`HarrisProposition48ExactStabilizerMackeyChild`) construct a child for `D` of prime degree
over `E`. They use primality only for the inequality of induction degrees. This module proves
that inequality from `1 < [D : E]` and repeats the two constructions under that hypothesis,
so that a child exists at every proper intermediate field, for instance at every level of a
tower of Galois extensions of prime degree.

## Results

- `MackeyChild.degree_lt_of_one_lt`: if `1 < [D : E]`, the induction degree
  `[closure Q D a : D]` of the Mackey child at `D` and `a` is smaller than
  `Q.inductionDegree = [L : E]`.
- `MackeyChild.CompletedBase.exists_auxiliaryMackeyChild_of_one_lt`: the Library's
  `exists_auxiliaryMackeyChild` with `1 < [D : E]` in place of the primality of `[D : E]`.
  For a completed base `A` of the child, a normalized reciprocity family `e` of the completed
  base, a character `η` of the child's local inducing field in general position, with the
  component condition at the child's place, and `Q` auxiliary-valid at parity `b`, there is a
  problem `R` that is an auxiliary Mackey child of `Q` at `D` and `a`
  (`IsAuxiliaryMackeyChild`), auxiliary-valid at parity `b`, of rank `Q.mackeyRank D a` and of
  smaller induction degree.
- `Proposition48Problem.exists_auxiliaryExactStabilizerMackeyChild_of_one_lt`: the Library's
  `exists_auxiliaryExactStabilizerMackeyChild` with `1 < [D : E]` in place of primality. If
  `Q` satisfies the one-place exact-stabilizer hypotheses at parity `b`
  (`IsAuxiliaryExactStabilizerValidAtParity b`), then for every intermediate field `D` with
  `1 < [D : E]` and every `E`-automorphism `a` of `L` there is an auxiliary Mackey child `R`
  of `Q` at `D` and `a` satisfying the same hypotheses at parity `b`, of rank
  `Q.mackeyRank D a` and of smaller induction degree.

## Proofs

*Degrees.* `[closure Q D a : D] ≤ [L : D]`, and `[L : E] = [D : E] · [L : D]` with
`[D : E] > 1` and `[L : D] > 0`.

*The child of a completed base.* The proof is that of `exists_auxiliaryMackeyChild`: the
child `R` has base field `D`, inducing field `MackeyChild.inducingField Q D a`, normal
closure `MackeyChild.closure Q D a`, the completed base and the place `A.place a hUnique`,
the auxiliary character `η` and the global character `Q.mackeyCharacter D a`. Its relation to
`Q` uses the identity isomorphisms and `basePlace_liesOver`. Validity uses
`mackeyCharacter_inherits`, `quadraticField_split`, `isNormalClosure`,
`prime_mem_basePlace`, `place_compatible` and the uniqueness of the places above the base
place and its conjugate. The degree inequality is `degree_lt_of_one_lt`.

*The exact-stabilizer child.* The proof is that of
`exists_auxiliaryExactStabilizerMackeyChild`, with the previous result in place of
`exists_auxiliaryMackeyChild`. The completed base is `completedStage Q hP D`. The private lemma
`exists_compatibleWeilLift` gives a local Weil element lifting `a`. The construction
`mackeyFieldCharacter` gives `η` with the component condition `place_hasComponent`, and
`commonClosureReciprocityExistence` a normalized reciprocity family. The parent's exact Weil
stabilizer is turned into a global condition on norms of units
(`PlaceDatum.exactWeilStabilizer_iff_global`), transported to the child's character by the
private lemma `mackeyGlobalStabilizer`, and turned back into the child's exact Weil
stabilizer and general position (`generalPositionOfExactStabilizer`).
`proposition48ExactStabilizerMackeyInheritance` upgrades the auxiliary child to
exact-stabilizer validity.

The private lemmas `globalUnitComponent_comap`, `mackeyUnitComponent`, `normUnits_tower`,
`mackeyGlobalStabilizer` and `exists_compatibleWeilLift` repeat the private lemmas of the same
names in `HarrisProposition48ExactStabilizerMackeyChild`, where they are local to the module.

## Source

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed pp. 201–203, where the
induction hypothesis is applied to the Mackey constituents `I(a, i, ξ)` along a tower
of prime steps. See also condition (4.12) in the proof of Lemma 4.7, p. 204. Registered
`harris-1998-local-langlands`. The construction at an arbitrary proper intermediate
field is derived from the child degree inequality.
