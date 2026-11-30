# Relative Jacquet comparisons for induced traces

`relativeInducedDistribution_jacquet_self` identifies the relative Jacquet quotient by the trivial radical with the original coefficient representation. The equivalence maps the class of a vector to the vector itself and commutes with the descended intertwiner. When the source shape is given by a refinement equal to the original shape, the proof uses that equality to transport the coefficient representation.

`relativeInducedDistribution_jacquet_transitivity` uses `relJacquetTransitivity` to identify successively taking two relative Jacquet quotients with taking the quotient for the composite refinement. The relation `relJacquetTransitivity_twist` compares the two intertwining operators on quotient classes. In each case `twistedDistribution_relInduced_congr` passes the coefficient equivalence and its compatibility with the operators to an equality of induced distributions. The two comparisons give the whole-source and iterated-restriction terms in Rogawski (1988), Lemma 8.2, for the unnormalized functors on standard Levi products.

`relJacquet_admissible_finiteLength_of_charZero` obtains a block refinement from the inclusion of the two standard parabolics. It uses the p-adic topological data on the original characteristic-zero field and applies the preservation results for the relative Jacquet action in those coordinates.
