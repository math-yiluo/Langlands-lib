# The connected source for a proper mixed induction

`MixedInducedTraceStatement` is a derived form of the source calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix D.2, pp. 181–182, including the restriction in Remark D.2.2. The ordinary Whittaker comparison comes from Theorem 1.8.1(1), p. 27. The calculation identifying the paired map uses the transfer approach of Lemma 6.3.1, pp. 106–107, and the conventions of §1.10, p. 30.

## Packet and operator data

Take a presented tempered key $x$ and a proper induction with presented residual key $y$. The packet table uses the trivial group at split $O(0)$. Assume pairing, multiplicity freeness and ECR2 for the smaller tempered keys on the residual group. Use `OrderedImageStatement`, `OrderedLiftingStatement`, the reflections and `MixedLevi.ResidualData` of [the mixed packet calculation](MixedPacketActionStatement.md) for a residual component $s$ and its shift $\epsilon$. For a group of kind different from even orthogonal, also require Whittaker multiplicity at most one on the full residual packet members.

Write $Q$ for this packet and $\rho_j$ for its representation at occurrence $j$. Take the normalized parabolic operators at the same lift for each inducing class. Its Levi action separates as a periodic automorphism $\theta$ of the GL product and conjugation by $\epsilon$ on the residual group. Require an extension $U$ for $\theta$, ordered cut geometry, and `MixedLevi.CycleComparison` for its twisted distribution. The comparison includes the single group transfers, matching and distribution identities. The GL product Whittaker space has dimension one and $U$ preserves its functionals. Individual GL slots need not be selfdual.

## Action and counts

Let $m$ and $n$ be the component indices of the ambient and residual point groups. Let $k=2$ for split $O(0)$ as residual group and $k=1$ otherwise. If $d_j$ denotes the dimension of the residual Whittaker space at $j$, the claims are

$$\sum_j d_j=n,\qquad kn=m.$$

`MixedLevi.InducedSource` packages the following consequences. For each occurrence the paired extension on the inducing space equals
$\langle s, j\rangle (U\otimes\rho_j(\epsilon))$. It preserves every functional for the product of the two Whittaker data. The formula uses the occurrence's component sign, even when the inducing family is indexed by support.

Assume the [ordinary induction hypotheses](InducedRestrictionTraceStatement.md) with the two-piece geometry precisely in the case $k=2$. They include the common cell comparison or the inside comparison for a generic inducing member, the stated Haar and topology hypotheses, admissibility, finite splittings on the identity subgroup and the Whittaker multiplicity bound on their irreducible summands. The Whittaker space of each full induction has dimension $kd_j$, and the paired self-map fixes all its Whittaker functionals by precomposition. Dimensions here use `Module.finrank`.

`WhittakerRestriction.ConnectedTrace` gives `FixesGeneric` and counts all $m$ generic occurrences with repetitions. It identifies the unscaled trace on a test extended by zero with the trace on the subgroup for restricted Haar measure. Each generic diagonal coefficient is one. After division by $m$ the total generic contribution is one, also realized by a test taking value one on generic characters and zero on the others. This is the source identity. It leaves the target distribution comparison, the realization of the transfer inputs and any exceptional Whittaker equation separate.
