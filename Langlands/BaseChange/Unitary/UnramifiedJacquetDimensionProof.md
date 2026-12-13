# Counting generators in the Jacquet support filtration

`unramifiedJacquetDimension` proves `UnramifiedJacquetDimension`. It uses the geometry behind generic uniqueness for principal series (compare Casselman, *The unramified principal series of p-adic groups I*, 1980, §3, p. 397). The estimate here applies at singular characters as well. The rational Bruhat and topology arguments follow the construction in `UnramifiedGenericMultiplicityOneProof`, with the orbit calculation reduced to generation of the underlying vector space.

The rational point identification gives a Hausdorff, second countable, nonarchimedean group. The proof transports compactness of the parabolic quotient and containment of compact subsets of the unipotent radical in compact subgroups from the corresponding rational point theorems. Continuity of the projection to the torus follows from the semidirect decomposition of the Borel.

A cocharacter for the Borel allows `rationalBruhat` to enumerate the rational double cosets. The centralizer of the maximal split torus identifies with the given Levi torus. Thus images of split torus normalizer representatives normalize the Levi. Taking inverses gives the convention needed by the orbit ordering. The number of steps equals the cardinality of the model Weyl group by `relativeWeylEquiv`.

The proof takes the Jacquet support filtration for this ordering, twists back by the half modulus and transports the result to the ordinary unipotent coinvariants of the given principal series. On each graded quotient `jacquetOrbitIso` gives the coinvariants of the compact induction from the orbit stabilizer, with twists. By `splitKernelCompactCoverEquiv` the underlying space is isomorphic to a quotient of the inducing line by the relations from the intersection with the projection kernel. The image of $1$ spans even if the quotient is zero.

Finally `dimension_of_filtration` lifts one generator from each graded quotient. In each successive step, subtracting a multiple of that lift places a vector in the preceding step. Induction therefore gives a spanning family indexed by the steps, proving both finiteness and the dimension bound.
