# Pullback of a transfer choice along the endoscopic isomorphism

`Weil.PointTransport.pull_choice` takes a choice for $E$ at $(\alpha(h),g)$
and constructs one for $E$ at $(h,g)$ using the conjugate of $j_H$ by $x$.
The two Weil sections stay fixed in this step. The construction uses
[transport on tori](WeilPointTransport.md) and rationality of the splitting
of $H$. It applies to the products in Langlands–Shelstad (1987), §3.7, p. 28.

`pull` replaces the map $i:S\to J$ by $\alpha^{-1}\circ i:S\to H$.
The abstract tori $S,T$, the map $f:S\to T$, the point on $S$ and its
image in $T$ are unchanged. The [coordinate lemmas](WeilPointCoordinates.md)
give the rational point equation, admissibility of $f$ and the required
description of the dual torus embedding.

The fields of a choice indexed by [roots](MaximalTorus.md) require care.
`pull_roots` identifies the roots on $S_K$. Consequently the same ambient
roots pull back along $f_K$ to endoscopic roots. These two equalities of
root sets preserve the endoscopic discriminant in $\Delta_{IV}$ and the
selection of roots in $\Delta_{II}$, respectively. Applying
[`LocalConjugacy.reindex`](WeilLocalConjugacyProof.md) to the equality of
ambient root subsets transports the endoscopic root pairing, its base
and its root homomorphisms. It supplies a value witness for $\Delta_{III_2}$
and proves equality of the selected values.

The inputs to $\Delta_I$ and the quasi-split $\Delta_{III_1}$ are unchanged.
Substitution now gives equality of both `deltaQuasiSplitPart`, the product
$\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$ used for an inner form,
and `deltaZero`, the five-term quasi-split product.
