# Removing the centre in the Cartan saturation estimate

`CompactBound F L` packages the uniform volume estimate `Bound` on every compact subset of a fixed Lie algebra $L$. It quantifies over all abelian linear subspaces $T$ and all additive Haar measures on $L$ and $T$. The constant may depend on these choices and the compact set. It works simultaneously for all open parameter sets with adjoint kernel $T$ and constant positive half-discriminant.

`CenterDescentStatement` is an internal step in induction on dimension for the Cartan saturation bound. Over a characteristic-zero nonarchimedean local field $F$, let $L$ be a finite dimensional Lie algebra whose radical is its nonzero centre. Assume `CompactBound` for every Killing algebra over $F$ of strictly smaller dimension in the same universe. Then `CompactBound` holds for $L$. All these algebras have the module topology and its Borel measurable structure.

The motivation is the direct sum of the centre and the derived algebra. A parameter subspace supporting a nonempty regular set contains the centre, and the automorphisms defining saturation fix that centre pointwise. This suggests separating the central parameter from the smaller Killing algebra on which the induction hypothesis applies.
