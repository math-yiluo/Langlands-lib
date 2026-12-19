# Generation by the ideals of points

`Multidegree.generated` works on a reduced scheme of dimension at most one
that is proper over a field.
Let $U$ be a subset with finite complement. Suppose the reduced ideal of
every closed point in $U$ is invertible and its class belongs to a subgroup
$H$ of the Picard group. Then every Picard class belongs to $H$.

`moduleClass` uses the dual as a tensor inverse to form the additive
Picard class of an invertible module. `idealClass` applies this construction
to an invertible ideal $I$, so its sign is that of $\mathcal O(-D)$ for
$D=V(I)$. The tensor and pullback formulas follow from the ideal product
isomorphism and `nonempty_pullback_toModules_iso`. Pullback here requires
the inverse image ideal to be invertible too.

For `idealClass_mem`, take a maximal counterexample among invertible ideals
supported in $U$, using the ascending chain condition for ideal sheaves.
Its support is nonempty and contains a closed point. For that point's
ideal $P$ we have $I\subseteq P$. The colon formula in
`WeilConjectures.AlgebraicGeometry.Hilbert.Curve` gives $I=(I:P)P$ with
$(I:P)$ invertible. The latter strictly contains $I$ by cancellation and
$P\ne\mathcal O$. Its support remains in $U$, so maximality and the
product formula yield a contradiction.

To pass to arbitrary line bundles, take an ample module $A$ using
`exists_isAmple_of_dim_le_one` and the projective immersion obtained from it.
Choose a closed specialization of each point outside $U$ and of each generic
point. There are only finitely many chosen points. `avoid_closed` adapts
the argument of `Scheme.Modules.exists_forall_mem_compl_support_zeroLocus`
to $M\otimes A^n$ with an extra invertible factor $M$. When adding a point
to the finite set, Serre generation applied with the ideal of the previous
points gives a section generating at the new point and vanishing at the
previous ones. Add this section if the previous section vanishes at the new
point. The resulting section works for every sufficiently large $n$.

The ideal of the zero scheme of the section avoids all the prescribed generalizations.
On an affine open where it is principal, the generator belongs to no
minimal prime. Reducedness makes it a non-zero-divisor, so this is a Cartier
ideal. The section identifies its dual with $M\otimes A^n$. Apply this
construction also to the trivial bundle for the same $n$, then subtract
the classes. This proves the generation assertion without a smoothness
hypothesis on the omitted points.
