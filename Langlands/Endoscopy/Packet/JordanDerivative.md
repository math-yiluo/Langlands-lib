# A single derivative or the terminal chains

This is the finite part of the multiplicity-one case of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Theorem C.4.3 and Corollary C.4.5](https://arxiv.org/abs/2410.13504v3), for use in §5.2. A length $d$ corresponds to the exponent $x=(d-1)/2$. On discrete data, the two tests permitting a nonzero derivative are

* $d>2$ and agreement of the value with the value at $d-2$ over the same base whenever that block occurs (`CanLower`),
* $d=2$ and value one.

`derivative_or_reduced` proves that failure of both tests everywhere implies `Reduced`. Indeed, each length above two must then have a predecessor with different value. As the values square to one, different values are negatives of one another. Every length two must have value $-1$. The proof of this implication works even before imposing multiplicity one. It contains no assertion about actual derivatives.

For positive lengths, distinct and of common parity over each base, and values squaring to one, `Reduced.chains` and `reduced_of_chains` identify this predecessor criterion with `IsCuspidalChain` on every fiber. A predecessor rules out a gap. The predecessor of an upper neighbor must be the lower neighbor by parity and distinctness, giving alternation. A shortest even block must have length two. The result follows from `chain_of_no_gap`. Conversely, in the enumeration of each chain, any length greater than two lies at a positive index. The preceding index supplies the predecessor with opposite sign, and a length two lies at index zero in an even chain.

These tests allow induction one derivative at a time. Lowering can create a repeated block, which is covered by the first reduction in §5.2.
