# Support, normalized functors and occurrence under a connected realization

`RationalTransportStatement` is an internal comparison for the parabolics in AGIKMS, arXiv:2410.13504v3, Appendix C.1, pp. 165–167, and the constituents in Lemma 7.2.3 on p. 125. It combines the Library rational cuspidal series theorem, normalized functors of `Aubert.General`, contraction on `ParabolicRootPresentation` and the `ClassicalLevi.Occurs` convention.

For a nonarchimedean local field $F$ and any topological group chart $e:X=\mathbf G(F)\to G$ as in `RationalRealization`, every smooth irreducible complex representation $\pi$ on $G$ in carrier universe `max (u+1) v` has $e^*\pi$ in a standard rational cuspidal series. This statement includes admissible irreducibles without requiring admissibility.

Suppose further that $G$ is Hausdorff, locally compact and totally disconnected with continuous group operations. For any topological field carrier $E$ with an $F$-algebra structure, take a classical Levi with product coordinates and the two realizations of its triple given by `RationalData`. No compatibility of the topology on $E$ with the algebra map is used. Denote the literal and standard Levi identifications by $a,b$ and the corresponding rational parabolics by $q,J$. For arbitrary representation spaces in universe $v$ the conclusions are

* Natural isomorphisms $a^*r_P\simeq r_q e^*$, $e^*i_P\simeq i_q a^*$, $b^*r_P\simeq r_J e^*$ and $e^*i_P\simeq i_J b^*$ for the normalized functors.
* Equality of both radical Haar moduli with the corresponding pullbacks of the concrete modulus.
* Strict positivity on the scalar cocharacter for every restricted root in any compatible parabolic root presentation. The split component may have other directions.
* Equivalence of concrete occurrence of $\rho\boxtimes\sigma$ with each of `PointOccurs` and `StandardOccurs`, including irreducibility of the tensor and occurrence as a quotient of a subrepresentation.

The comparisons assume the realization. They do not establish group-specific existence, descent to disconnected groups or the temperedness criterion.
