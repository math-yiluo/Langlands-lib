# Products of local interpolations at rational conorms

`Coordinates.LocalExpansion` is a sufficient condition for the joint
interpolation of [ArchCentralInterpolation](ArchCentralInterpolation.md).
It isolates the local distribution identities and the global coefficients
one would need in an expansion at a linked conorm. It applies to singular
conorms as well. The existence of the expansion is a hypothesis.

At a place \(i\), a `Local.Sample` is either a source manifold test or an
auxiliary target test. On this disjoint union `Local.regular` evaluates a
regular row by the raw transfer sum on the source and the stable orbital
integral on the target. The row carries both choices of representatives.

Fix the evaluation maps of [ArchCentralConorm](ArchCentralConorm.md). For
every admissible triple \(U\), linked rational conorm \(q\) and target
orbital data \(r\), `LocalExpansion` requires finitely many scalars \(a_j\)
and local functions \(b_{ji}\) on samples satisfying

\[
 O_{U}(\mathrm{source}(f))
   =\sum_j a_j\prod_i b_{ji}(\mathrm{inl}(f_i)),\qquad
 SO_{r}(\mathrm{target}(g))
   =\sum_j a_j\prod_i b_{ji}(\mathrm{inr}(g_i)).
\]

Here \(O_U\) denotes the special orbital integral of `U.pair` and \(SO_r\)
denotes `r.orbital`. These formulas must hold for all families \(f,g\).
For each \(j,i\), `Interpolates` must hold for \(b_{ji}\) with respect to
`Local.regular`. Thus any finite list containing samples from both sides
must admit one set of row coefficients for that function.

## Proof

This is an internal consequence of finite distributivity and the definition
of `Interpolates`. In `Interpolates.prod`, take the coefficients \(c_i\)
provided locally on a fixed finite set of parameters. Sum singletons on
tuples in \(\prod_i\operatorname{supp}(c_i)\), assigning a tuple \(t\)
the coefficient \(\prod_i c_i(t_i)\). `Finset.prod_univ_sum` converts the
resulting row expansion into the product of the local expansions. This
argument also works for empty supports. Linearity gives `const_mul` and
`sum` by scaling or adding the coefficient vectors.

`Coordinates.interpolate_products` first projects a sample of global
test families to the corresponding local sample at each place, retaining
its source or target tag. It then applies the product and linearity lemmas.
Substitution of the two orbital formulas gives `joint_of_localExpansion`.
For matching families the regular row products agree, so
`pureMatching_of_joint` gives `pureMatching_of_localExpansion`. No condition
on the central multiplier or averaged matching is used.
