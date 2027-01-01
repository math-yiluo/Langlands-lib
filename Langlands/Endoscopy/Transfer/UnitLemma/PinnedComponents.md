# Components of the pinned fixed torus

`PinnedComponentsStatement` expresses the Galois comparison in J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.6, pp. 64–65 and §5.7(ii), formula (3), pp. 66–67.

For a pinned `DiagramReference` choose a torus \(V\) realizing the neutral fixed group of the reference automorphism on \(T^*\). On geometric points in the ambient group write \(R=T^{*,\theta^*}\) and \(W=V(\bar F)\). The choice of \(V\) precedes the choice of an unramified diagram. In each such diagram write \(I=Z_G^{\theta^*}G_\eta\) and \(N=G_\eta\) for the isotropy subgroup and the connected centralizer on geometric points.

Given any surjective homomorphism \(q:I\to C\) to a finite abelian group with kernel \(N\), there is a surjection \(p:R\to C\) with kernel \(W\). Every class has a common central representative fixed by \(\theta^*\) of order prime to the residue characteristic. Equality of the two images is preserved by every Galois automorphism. Inertia acts trivially on \(R/W\), and the subsets of \(C\) fixed under the two induced actions agree. Thus the fixed component count used in `TwistedCountStatement` is Waldspurger’s \(c_{T^*}\) in this diagram.

The pinning supplies a regular fixed direction. Conjugation of the moving torus to the reference torus transports both fixed groups and their neutral tori. Central representatives are unchanged by this conjugation, and each neutral subgroup is Galois stable. This gives the comparison without requiring the conjugating point to be rational.
