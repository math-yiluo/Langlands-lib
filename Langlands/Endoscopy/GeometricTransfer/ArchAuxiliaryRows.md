# Matching rows under a change of auxiliary extension

Mœglin–Waldspurger, vol. 1, I.2.5, pp. 38–39 relates the two sets of
transfer factors by the same multiplier that identifies the auxiliary
tests. `RelatedFactors` compares a pair of rows, allowing different
norm charts on the same source. It requires equality of the absolute
pinned determinants and the identity
$$
 \Delta_2(\epsilon,p)=z\Delta_1(\delta,p)
$$
at every source point, with the factors extended by zero and $z$ a
nonzero complex scalar. In particular the norm loci agree.

`row_auxiliary` uses the [raw expression for each normalized
row](ArchMatching.md) and compares the sums by rational conjugacy
classes on that locus. The rational representatives in the two sums
can differ. After replacing the second factor by $z$ times the first,
the rational covariance law for the first factor contributes
$\omega(x)$ for a change by $x$. Under the compatibility of the first
measure system, the [full centralizer orbital integral](ArchRowCovariance.md)
contributes $\omega(x)^{-1}$. The moving determinants agree by conjugacy,
so only $z$ remains.

Assume the [stable identification](ArchAuxiliaryDual.md), two continuous
transfers, and determination by the rows of the second transfer. If every
such row has a paired first row with `RelatedFactors` for the gluing
weight, `transfer_auxiliary` identifies the second transfer with the first
followed by gluing. Evaluating a stable distribution on this equality
gives `transpose_auxiliary` for corresponding semisimple supports. The
identity is in fixed Haar coordinates.
