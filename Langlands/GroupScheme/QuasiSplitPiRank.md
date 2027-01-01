# Adding split ranks in finite products

`Langlands.GroupScheme.quasiSplitPiRank` proves `QuasiSplitPiRankStatement`
by induction on finite types. Its binary rank calculation `splitRank_tensor`
applies to any two connected reductive groups $G,H$ over the same field.

For the upper bound, take a closed embedding of a split torus in $G\times H$.
Apply `IsSplitTorus.exists_factor_isSplitSubtorus'` to its projections.
The projections factor through split subtori $A$ of $G$ and $B$ of $H$.
The induced map to $A\times B$ is a closed embedding because its composite
with the closed embedding in $G\times H$ is the original embedding.
For two split tori the disjoint union of splitting index sets gives a
splitting of the product. Thus the original rank is at most
$r(A)+r(B)\le r(G)+r(H)$, where $r$ denotes split rank. Taking the
supremum gives the upper bound.

For the reverse inequality, take a maximal split torus in each factor.
The rank clause of `maximalSplitTorusConjugacy` identifies their ranks with
$r(G)$ and $r(H)$. Their product embeds as a closed subgroup and has
rank $r(G)+r(H)$ by the same splitting calculation.

The empty product is isomorphic by `piEmptyIso` to the split torus of
rank zero. A split torus is quasi-split by the split torus centralizer
criterion applied to its identity homomorphism, whose centralizer is the
torus itself. For the induction step, `piOptionIso` splits off the new
factor. Apply `IsQuasiSplit.tensor` and the binary rank formula, and split
the sum by `Fintype.sum_option`. Reindexing preserves both conclusions by
`piEquivIso` and invariance of finite sums under equivalences.
