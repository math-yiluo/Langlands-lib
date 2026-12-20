# A common extension for each connected residual class

`Langlands.Endoscopy.Tempered.ResidualDescentStatement` supplies the compatibility of the diagonal maps in `ResidualRestriction`. It is an internal restriction argument for the normalization in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 6.3.1 on pp. 106–107, with the conventions of Remark 1.6.2 on pp. 22–23 and Remark D.2.2 on p. 182.

Use the hypotheses of `ResidualNaturalityStatement` and the packet signs in `PacketTable.Paired`. The given automorphism $\theta$ of the connected subgroup $H$ is conjugation by the prescribed representative $\epsilon$. For each full occurrence $b$, assume admissibility of its restriction and choose a splitting $S_b$ of that restriction. The tag of the $k$-th summand specifies an equivalent model $\rho_d$. Pick one summand $(b_d,k_d)$ with each tag $d$. Neither stability of the summands under $\epsilon$ nor a comparison of their extension maps is assumed.

There are units $p_d$ and extensions $T_d\colon\rho_d\to\rho_d\circ\theta$ with $p_d=\langle s,\pi_{b_d}\rangle$, $T_d^2=1$, and $T_d=1$ when $\epsilon=1$. For **every** $H$-morphism $f\colon\rho_d\to\pi_b|_H$,

$$
f\, p_d T_d = \langle s,\pi_b\rangle\,\pi_b(\epsilon) f .
$$

In particular the product $p_d T_d$ is independent of the picked realization, by injectivity of a realizing inclusion. The statement gives `ResidualRestriction` with all summands tagged and projections left inverse to inclusions. Its weight for $d$ is the number of occurrences with that tag across the $S_b$, divided by the catalog component index. The tags need not distinguish equivalent models. To count by isomorphism class, choose one tag per class.

The construction uses naturality first on the idempotent projecting onto the picked summand. The full pairing is a nonzero sign, so $\pi_{b_d}(\epsilon)$ preserves the image. Restricting this involution and transporting it to $\rho_d$ gives $T_d$. Naturality on the composite of the projection to this model with an arbitrary $f$ gives the displayed equation. Taking $f$ from each other realization supplies the scalar change of extension required in `ResidualRestriction.fixed`. In the connected case one obtains the same ordinary sign at every copy, while the outer case compares the paired maps even when the full signs differ.
