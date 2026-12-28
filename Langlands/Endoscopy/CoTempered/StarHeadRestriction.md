# Endpoint coefficients on a normalizing subgroup

`StarLinearSegment.Head T S m` exhibits the given smooth GL representation $S$ as a strong segment head of cuspidal rank $m$ over the p-adic field with topology $T$. Its degree can be given by any expression equal to the degree of the segment. Let $U$ be a closed subgroup and $M$ a subgroup of its normalizer.

`Head.Action` describes a representation $W$ of $M$ by one of two tests.

* If $U$ is trivial, $W$ must be equivalent to the restriction of $S$ to $M$. This includes the length-one endpoint.
* `StarLinearSegment.Split` takes $U$ to be the radical of a proper standard two-block split between cuspidal blocks, with $M$ contained in its embedded Levi. It asks for terminal and initial segment heads whose external tensor, restricted along the block coordinates on $M$, is equivalent to $W$.

`StarHeadRestrictionStatement` asserts irreducibility of $S$, vanishing of its ordinary coinvariants for standard cuts $(n-k,k)$ with $0<k<n$ and $m\nmid k$, and equivalence of the Haar-normalized Jacquet action on $M$ with $W$ under either test. It is a derived application of the two-block formula in `StarLinearSegment` to the orbit coefficients in the segment calculation for AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176.
