# Finite local characters in discrete trace weights

`kpDiscreteTestProduct` composes a bounded operator $L$ on the automorphic
Hilbert space with the finite product of the `kpLocalHeckeOperator` actions
on its left. The order is `Finset.univ.toList`. The local groups act through
homomorphisms to the adelic cover with continuous orbit maps.

`exists_kpDiscreteTraceWeight_factor` concerns a member $X$ of a family of
irreducible subrepresentations. Assume the local groups are second countable
locally profinite groups equipped with Haar measures, distinct local images
commute, and $X$ is isotypic at each place for the specified irreducible
admissible representation $\rho_p$. If $L$ commutes with the local actions and
all the resulting products are trace class, then

$$
 b_{Y(f)L}(X)=a\prod_p\Theta_{\rho_p,\mu_p}(f_p)
$$

for all families of Schwartz–Bruhat tests, where $b$ denotes
`kpDiscreteTraceWeight`, $Y(f)L$ denotes `kpDiscreteTestProduct`, and $a$
is a complex constant independent of $f$. Neither the nonvanishing of $a$
nor invariance of $X$ under $L$ is required.

The proof restricts right translations to $X$ by `kpSummandAction`. To show
that occurrences separate bounded operators on $X$, compose their difference
with orthogonal projection. The kernel is closed and contains every local
occurrence range on which the operators agree. The closure condition of
`IsKPL2RightTranslationIsotypic` puts all of $X$ in this kernel.

`kpLocalHeckeOperator_onto` combines commutation with orthogonal projection
and passage of the inclusion through the orbit integral. Induction over the
list of places in `kpDiscreteTestProduct_compression` then identifies the
compression with `kpFiniteTestProduct` on $X$ composed with the compression
of $L$. This last compression commutes with local actions by equivariance of
the projection. Trace class passes to compression, so
`exists_kpFiniteTestProduct_trace` applies. `kpDiscreteTraceWeight_eq`
identifies this trace with the stated weight.
