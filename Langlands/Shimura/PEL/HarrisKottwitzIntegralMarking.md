# Transport of integral lattice conditions along a rational marking

`VirtualDatum.IntegralMarking` records an abelian scheme $A$ over the given field and a rational isomorphism $e:A\to B$ for which $U=(e^{-1})^*$ sends the image $I$ of the integral Dieudonné module of $A$ exactly onto the prescribed lattice $N$ of $B$. This orientation comes from contravariance of the realization. `nonempty_of_stable` uses `DieudonneLatticeRealizationStatement` as a hypothesis for full lattices stable under Frobenius and Verschiebung.

The remaining properties follow from any such marking. `integral_iff` uses injectivity of $U$ to recognize $I$ as the inverse image of $N$. `functional_iff` tests a functional on $N$ by its values on the images of the integral vectors of $A$. For two rational endomorphisms intertwined by $e^{-1}$, `intertwine` derives the corresponding commutative square on pullbacks from `VirtualDieudonne.pull_comp`. Thus `transport_order` carries preservation of $N$ to preservation of $I$.

For `transport_period`, apply the injective image operation induced by $U$ to both sets. The endomorphism square and the iterated Frobenius square identify the resulting sets with the given equal images of $N$.

Finally `transport_perfect` carries a self-duality test for the rational form on $B$ to the integral lattice of $A$ for its pullback. Every functional on the rational space of $A$ is the composite of one on $B$ with $U$. The result follows from `functional_iff`, `integral_iff` and the naturality of the polarization operator in `pullEquiv_frameOperator`. These transport laws are derived from the marking equation and functoriality.
