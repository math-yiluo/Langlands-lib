# Transfer of holomorphy and nonvanishing from the pointwise comparison

`refinementHolomorphy_of_pointwise` derives `RefinementHolomorphyStatement` from
`RefinedIntertwiningAtPointStatement`. It formalizes the transfer in the proof of
Mœglin–Waldspurger, Proposition I.10, p. 639, using the permutation that moves each coarse
block together with all of its refined blocks in their original order.

The proof applies the refined holomorphy hypothesis to `refinedPermutation B S σ`. The
pointwise comparison gives coarse holomorphy. A presentation regular at the refined
parameter supplies a refined value. For any coarse value, the comparison identifies the
refined value composed with the source equivalence with the target equivalence composed
with the coarse value. If the coarse value vanishes, the target equivalence sends it to
zero and surjectivity of the source equivalence makes the refined value zero on every
vector. This contradicts the refined nonvanishing hypothesis.

[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, 1989](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
