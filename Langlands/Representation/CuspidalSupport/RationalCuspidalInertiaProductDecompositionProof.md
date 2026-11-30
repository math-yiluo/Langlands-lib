# The cuspidal inertia-product decomposition in Renard VI.3.5

`Langlands.CuspidalSupport.rationalCuspidalInertiaProductDecomposition` proves
`Langlands.CuspidalSupport.RationalCuspidalInertiaProductDecompositionStatement.{uF, uV}`.
For every ambient smooth complex representation, the proof constructs a
coproduct with one component in each of the published `Option`-indexed
factors and shows that all intertwiners between distinct factors are zero.
The `none` factor excludes every nonzero cuspidal actual subquotient. At
`some c`, every irreducible actual subquotient has inertia class `c`.
[Statement](RationalWholeCuspidalDecompositionStatement.md)

The source is the refined decomposition in David Renard, *Représentations des
groupes réductifs p-adiques*, French edition dated 9 July 2026, VI.3.5,
printed pp. 146–147 / PDF pp. 152–153. The source is registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
Renard regroups compact irreducible types of the norm kernel into
conjugacy orbits, using the correspondence of VI.3.3, second remark,
printed p. 145 / PDF p. 151. The Lean assembly uses the two-factor splittings
of VI.3.3.1 and VI.3.5 and the subquotient argument of Appendix A.IX,
printed p. 268 / PDF p. 274. As in A.IX, an irreducible subquotient of
the quotient by a sum would have to survive the removal of each
applicable summand.

## Inertia classes and the actual standard family

At each class `c`, the proof takes a cuspidal irreducible representative
from the defining existential and applies `rationalCuspidalInertiaDecomposition`
to the ambient object. In this individual splitting, compact restriction
types and their comparison with unramified twists enter through
`rationalNormKernelFiniteRestriction` and `rationalNormKernelTwistEquivalence`.
The assembly uses `rationalIrreducibleInertiaClass_eq_iff` to turn the
resulting twist-orbit condition into equality with `c.val` and the
complementary condition into inequality with `c.val`. Both conditions
thus concern the published quotient class, independently of the
representative chosen for the splitting.
[Individual inertia splitting](RationalCuspidalInertiaDecompositionProof.md)

The two splittings elaborate with the same `rationalPointTopology F G.X`,
simple-root enumeration and semidirect family as the target. The proof
uses `isCuspidal_of_rationalCuspidalInertiaClass_eq` to compare class
membership with the target's cuspidality predicate. In that comparison,
compact containment for the actual standard radicals places them in
`Plancherel.rationalCommonNormKernel G`. An actual unramified character is
trivial on this kernel, so the normalized Jacquet twist equivalence
preserves vanishing at every proper standard parabolic. Invariance under
smooth isomorphism then transfers cuspidality from a representative to
each irreducible in its class.
[Twist and topology comparisons](RationalCuspidalBlockVisibility.md)

## Coproduct and Hom vanishing

1. For an ambient object `V`, take the range in `V` of the remaining leg
   of `rationalWholeCuspidalCategoryDecomposition` and the range of the
   block leg of each individual inertia splitting. Each range is an
   actual quotient of its source. Transitivity of actual smooth
   subquotients gives the required factor property for the range, using
   the nonzero-subquotient condition at `none` and the irreducible one
   at `some c`.
2. Quotient `V` by the supremum of these invariant subspaces. If the
   quotient were nonzero, it would have an irreducible actual subquotient
   `D`, by `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`.
   A quotient map killing a leg of a binary coproduct restricts to a
   surjection from the other leg. The proof establishes this by composing
   with the other leg's projection and checking equality on both legs.
   Killing the remaining leg therefore makes `D` a subquotient of the
   cuspidal summand. This gives `D` its cuspidal inertia class `c`. Killing
   the block leg for `c` makes `D` a subquotient of that block's
   complement, which excludes `c`. Thus the ranges span `V`.
3. An irreducible common subquotient of two inertia factors would identify
   their quotient classes. An irreducible subquotient shared by an inertia
   factor and the remaining factor would be nonzero and cuspidal, contrary
   to the remaining-factor property. This proves disjointness for
   arbitrary objects of distinct factors. The image of a nonzero
   intertwiner would have an irreducible subquotient common to its
   source and target, so the Hom groups in question vanish.
4. `SmoothRep.invariantSubspaceCofanIsColimit` gives the coproduct with
   vertex `V` and legs the inclusions of the ranges. Disjointness gives
   independence, and the spanning equality gives surjectivity of the
   direct-sum map. The resulting cofan works for the full class index
   with its own universe, using finite sums of vectors inside `V`.
   [Invariant-subspace coproduct](../Category/SpanningDisjointCoproduct.md)

The field and carrier universes are independent. The proof uses the
statement's structural and topological premises at arbitrary
characteristic and relative rank, including the empty root system.
The subquotient and direct-sum arguments apply to representations of
arbitrary length and dimension.
