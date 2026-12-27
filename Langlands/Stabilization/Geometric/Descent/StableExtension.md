# Stable descent under a change of extension

`StableExtension.formula_iff` compares two `StableSum.Formula` expressions over the same quotient $Q$. This is an intermediate calculation for the first step of Arthur, *A stable trace formula II*, Corollary 2.2(b), p. 26. The construction starts with a specified lower sum and constructs an upper sum. Both use a single resolved coefficient system.

The data identify the local semisimple tuple with its component index in the quotient. The square of projections commutes on this component. The upper ambient label is the image under the map on the extended basis. `StableBase.liftRepresentative` supplies the upper global representatives. A vanishing indicator gives zero on both sides and requires no descendant data.

At a nonzero indicator, `StableTermLift` takes a descendant, its stable slice, the comparison of local tests and trace expansions in `StableSliceLift`, and arithmetic data. Its upper Jordan coordinate is constructed from the lower coordinate. The germ comparison proves it lies in the required local orbit. The comparison of the normalized sums then uses the two Levi expansions and equivariance for the diagonal action of rational points of the quotient component scheme. The same component may occur several times as a transformation of the chosen label, but the sum counts each label in its orbit once.

Write $Q_d$ for the neutral centralizer in the quotient and $G_d$ and $G'_d$ for its inverse images in the two covers. Write $t$ for `tamagawaFactor`, the arithmetic expression in terms of the fixed dual centre and its localization kernel. The two weights computed here are

$$i^Q(S,d)\frac{t(G)}{t(G_d)}\qquad\text{and}\qquad
i^Q(S,d)\frac{t(G')}{t(G'_d)}.$$

Here $i^Q$ denotes the stable ellipticity and boundedness indicator. The two `TamagawaSequence` inputs use the kernel of $l\colon G'\to G$. Extension of rational characters from $G'_d$ implies equality of the two restriction indices. The proof cancels this common factor as in the application of Kottwitz (5.2.3) on p. 27. The two indicators were computed on the very same rational point of the quotient. This proves equality of each summand, including its weight.

`ambient` applies (2.4) using `InvariantLeviTransportStatement` at the ambient trace system. `formula_iff` combines it with reindexing of the outer sum and finite support. It requires admissibility downstairs. The auxiliary `elliptic_of_ne_zero` detects membership in the upper stable elliptic domain from nonvanishing of the lower coefficient and proves upper admissibility. For a zero coefficient, membership in the upper elliptic domain would require a separate argument.

Arthur's weight in (2.9) uses the absolute ratio $\tau(Q)/\tau(Q_d)$ of (1.7). Identifying either covering ratio with this quotient ratio requires a further comparison along $G\to Q$ or $G'\to Q$ and the identification of the arithmetic factors with absolute Tamagawa numbers.

The theorem assumes the indicated extension, trace, local and arithmetic data and the invariant Levi comparison. It leaves the construction of these data and the comparison with trivial central character as separate problems.
