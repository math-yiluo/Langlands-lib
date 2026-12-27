# The ordinary action from the Arthur section of the packet

`Langlands.Endoscopy.Tempered.ArthurActionStatement` concerns a table place
with signed inducing data `S`. For each fixed class `c` it takes a
`GenericRealization` and `ArthurOperatorData` for that very realization.
Write \(a\) for the Weyl element of the place. The product `arthurLambda`
uses the pinned factors on the labels reversed by the signed matrix for
\(a\). Thus `ArthurLifts.values` gives the scalar of the realization as
\[
  \kappa(a)=\epsilon_a(0,1/2)/\lambda_a.
\]
The numerator is the product of units on the reversed weights. The labels
in the denominator and the weights in the numerator have distinct index
sets.

The assumptions are connected multiplicity one as in `ConnectedLines`,
the full Bruhat `Cells` for the product character, and smoothness of each
inflated inducing representation. Whenever the inducing Whittaker space
is nontrivial, take a lift whose representative is the representative of
\(a\) multiplied on the left by the Levi image of \((1,S.ε)\). This
preserves the pullback parabolic and its radical. `ArthurAt` requires
`ArthurCell` for this lift, with the original section reindexed along
that equality and the above \(\lambda_a\). It uses the signed word in the
chosen root coordinates. The two Jacquet continuations, the expansion
of the unnormalized entries, agreement on the integral region along an
accumulating set, and the pinned comparisons are hypotheses.

The conclusion gives `S.CommonCell` and `P.GenericActions`. All Whittaker
functionals on each full induction are fixed by the paired self-map.
For any indexed family of these inductions with splittings, `FixesGeneric`
gives pointwise identity on each generic summand. Both assertions extend
to each `Selection` on the identity component with the prescribed
identification of Whittaker data. No uniqueness of an inducing functional
on a disconnected group is required.

This is an internal deduction for the ordinary case of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§D.2, pp. 181–182. It combines the normalization of §1.7, pp. 24–25,
and Theorem 1.8.1(1), p. 27, with the signed inducing comparison and
Whittaker heredity. The existence of the signed source, the analytic
inputs and the selection are separate issues. A parabolic requiring
two cells and the exceptional outer equation are outside this statement.
