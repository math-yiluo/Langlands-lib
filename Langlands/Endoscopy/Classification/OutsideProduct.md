# Nonvanishing of a factored complementary distribution

Arthur, *The Endoscopic Classification of Representations*, §7.4, pp. 421–424, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, pp. 239–241, treat the factors away from the distinguished place in the late comparison. `OutsideProductStatement` gives a derived sufficient condition for nonvanishing on the span of complementary products. It concerns the distribution at the shifted origin alone.

An `OutsidePlace` records a group of points, an open subgroup bounding the allowed levels, and values on identity tests. The three alternatives for a varied finite place are as follows.

* `Single` uses a nonzero scalar multiple of a single irreducible character on the small compact open levels.
* `Bounded` uses [ordinary packet transfer](OutsideLevels.md) at the Arthur component on levels preserved by an involution, with principal coverage and both point identities.
* `Enlarged` uses [parabolic descent](OutsideLevels.md) in the extension range, including the residual restriction, symmetry and matching hypotheses there. This allows full induced models without unitarity or irreducibility of the inductions.

`OutsideSpace.FactoredOrigin` requires [measure and test coordinates](OutsideTensor.md) with a finite family of such places and a final factor. All the specified level tensors with roots of the final factor must be allowed. On the indicated products the distribution must factor as the finite values times a linear functional on the final test space. That functional satisfies the [trace criterion](OutsideTrace.md), including a nonzero scalar times a finite unsigned sum of unitary traces on the product span, the fixed vector, approximation and trace-class hypotheses. The last coordinate may include unvaried places as well as the real ones whenever these conditions hold.

Then there is an element of the product span on which the complementary distribution does not vanish. The hypotheses concern a given factorization. The result does not identify the factors of any particular globalization.
