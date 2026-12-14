# Products of local tests

`IsKPRestrictedTest K ω f` packages conditions on local factors for the geometric comparison with fixed central character. Each $f_i$ is an `IsKPFullTest` for $\omega_i$. Outside a finite set the level $K_i$ is compact, $f_i$ is one on $K_i$, and its support is contained in $Z(G_i) K_i$. These are hypotheses on the factors, with no assertion here that they match orbital integrals.

`kpRestrictedTest` takes the product of the values on a restricted tuple using `finprod`. The lemma `IsKPRestrictedTest.product` gives the finite product formula on all tuples integral outside $S$, once $S$ contains the exceptional indices. Hence the product is continuous on each space in the defining system of the restricted product topology. `IsKPRestrictedTest.continuous` uses its universal property to conclude global continuity.

`IsKPRestrictedTest.compact` bounds the nonzero locus by the central translates of one compact subset of the restricted product. Choose compact local sets $B_i$ bounding the local supports modulo centre, using $K_i$ itself wherever it satisfies that condition. The product of the $B_i$ maps continuously into the restricted product through a single space in the defining system. Its image is compact. Where the product test is nonzero, every local value is nonzero by the finite product formula. Factoring each coordinate as a central element times an element of $B_i$ gives the assertion. The tuple of central elements is restricted because it is the quotient of two restricted tuples.

This construction derives the topological and support properties needed for the product hypotheses in `KPFixedCentreTestProduct` directly from the definition of the restricted product.
