# Coordinates for a symmetric standard Levi

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2, p. 169, use the standard parabolic of $\mathrm{GL}_N$ with outer block sizes $d$ and middle size $N_-$. Write $m=N_-$ and $N=d+m+d$, with $d>0$.

`SymmetricBlocks.blocks` takes `Parabolic.threeBlocksRight` for $m>0$. For $m=0$ it uses `Shahidi.twoBlocks` of sizes $(d,d)$ so that all block sizes in `BlockShape` are positive. The interior cuts, indexed from zero, are exactly the positions $a$ with $a+1=d$ or $a+1=d+m$. This follows by enumerating the partial sums in the composition. Reversal interchanges the two positions, which coincide for $m=0$. Thus `stable` proves the symmetry needed for `BlockTwist.pinned`, and `SymmetricBlocks.pinned` gives that restriction for a continuous field involution over a p-adic field.

`coordinates` is the multiplicative equivalence from the actual product Levi to
$$
(\mathrm{GL}_d\times\mathrm{GL}_d)\times\mathrm{GL}_m.
$$
The two outer blocks remain in order. In positive middle rank the inverse inserts the middle block in position two. At rank zero the unique matrix in $\mathrm{GL}_0$ is the identity, and the inverse uses the existing two-block equivalence. `continuousCoordinates` proves continuity in both directions by checking coordinate projections. These are coordinates for the group. The description of the pinned action in them requires the additional matrix calculation with the signed antidiagonal.
