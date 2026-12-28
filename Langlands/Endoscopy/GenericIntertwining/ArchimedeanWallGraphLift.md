# Smooth sections for the refined parabolic

This internal construction compares two spaces of sections for the unnormalized wall integral in AGIKMS v3, Appendix A.6, p. 151. Let $A$ be a parabolic pair in the zero Levi of $P$, with coefficient $\tau$ and exponent $\alpha$. Let $a$ be a `PrincipalGraph` from the outer coefficient $\sigma$ to the Hilbert representation induced from $(\tau,\alpha)$ along $A$.

At any outer exponent $x$, `a.Relates F H` pairs a smooth section $F$ of the original induction with a smooth section $H$ of the refinement, at the combined exponent. It requires

$$
  (F(g), \operatorname{stagesSection}(H)(g))\in a.\mathrm{space}
  \qquad(g\in G).
$$

The second coordinate is the Hilbert class of $m\mapsto H(gm)$ on the inner group. It suffices to check the relation on the maximal compact subgroup. In a decomposition $g=ks$ with $s$ in the inducing subgroup, the two sections transform by a common scalar and the respective zero Levi actions. These preserve the graph. Either section determines the other, using injectivity of the graph projections and the isometry for induction in stages.

For irreducible unitary $\tau$, `PrincipalGraph.exists_lift` supplies such an $H$ for every compact-finite $F$, with $H$ itself compact-finite. First `exists_compact` gives a continuous covariant compact profile and its compact-finite Hilbert vector for the two-stage induction. Transport by the inverse of `refinementEquivalence` gives a compact-finite vector of the refined Hilbert representation. Admissibility there makes it smooth. The Library reconstruction recovers a smooth section, and a linear left inverse to the section embedding shows that its compact translates still span a finite-dimensional space. The formula `refinementEquivalence_embed` identifies the two-stage Hilbert class. Injectivity of the map from continuous compact profiles to $L^2$ then recovers the required pointwise identities on the compact subgroup.

The argument allows a nonimaginary inner exponent. It requires the graph on the inducing coefficient and gives no lift on arbitrary non-compact-finite smooth inputs.
