# Generic packet induction at a finite place

`InductionStatement` isolates the nonarchimedean inference of Theorem D.1.2
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, pp. 180 and
182–188. It is conditional on the indicated geometric and analytic inputs
of the proof in D.3.

Fix the characteristic-zero local field, a Whittaker datum $w$ on the
rational points of the quasi-split group, a Haar measure, a tempered
parameter and the constructed packet with its component group labeling.
`SmoothPacket.characters` uses the smooth irreducible representations
of this packet with their admissibility proofs.

For a centralizer element $x$, `realized x` indexes the endoscopic
factorizations with their constructed packets and matching relations.
Use all the endoscopic realizations in applying the statement to D.1.2.
Each `EndoscopicPacket` records a factorization of the full parameter
through the embedding of the lower L-group, with dual image the connected
centralizer of $x$, together with the lower rational points and their
Haar measure. Its labels vary with the Whittaker datum. Their values at
the identity are fixed, as required for the stable distribution. The
family of representations stays fixed under `relabel`. Identification of
the matrix L-groups with those of the rational groups, construction of
the packets, and realization of the normalized transfer relation are
part of supplying these inputs.

The geometric hypotheses supply a semisimple lift of each nonidentity
component and a realization for every proper semisimple element. For
each proper realization `Comparison` supplies the normalized regular
test from D.3, identifying its local field by a topological field
isomorphism and assigning a rational Whittaker datum to each regular
orbit on the endoscopic side.

The packet must have more than one member. For every proper
factorization in the family the two hypotheses of D.1.2 are separate.

* `ECR2` identifies the stable distribution on the lower group with the
  distribution weighted by the traces at the class of $x$ on all
  matching pairs of Schwartz–Bruhat functions.
* `LowerStrong` gives D.1.1 on the lower packet for every Whittaker datum.

The conclusion is `SmoothConjecture w Q`. Indeed, a lift of a nonidentity
component is proper, since an element centralizing the whole dual group
maps to the identity. At each such lift the regular comparison supplies
equation (†) of D.3. The finite component group inference then applies
to the indicators of nonzero Whittaker functionals on the original
packet. No local intertwining relation enters this implication.

As in Remark D.0.1 on p. 180, the use of ECR2 here limits where this
argument applies. For D.2.1 the lower packet and its `LowerStrong`
property can be used separately from `ECR2` and from `InductionStatement`.
