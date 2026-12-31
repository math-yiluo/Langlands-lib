# Modified coefficients for a lifted root function

`CoverScaledLaws` gives the scaled analogue of (1) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.3.2, pp. 347–348.
The variant on p. 348 treats trivial character and a root function as in
II.1.8. This statement concerns the root and pole calculations in that
variant. It uses equality of the two root functions at corresponding roots.
Admissibility and the construction of the auxiliary groups are external
to the calculation.

The linear injections `j`, `i` and `l` identify the absolute roots and
respect the projections first to the connected Levi centre over a splitting
field and then to the split component. For each scaled root `β` over the
splitting field, `multipleRootsB` selects the absolute roots defining its
auxiliary group. `ordinaryRootsAt` takes their ordinary nonzero restrictions.
The statement transports these two sets, their positive rational ray at `β`,
and the scaled roots at both levels.

For each pair of auxiliary groups assume `ArthurRho.RootCovers` for the
ordinary pole calculations at the given elements. The spaces for the two
rank-one representations are indexed by the same pair of corresponding
roots. Then `scaledLeading`, the sum of ordinary coefficients on the ray,
agrees under `i`. The same holds for `scaledRhoSplit` after the subtraction
of higher multiples in II.1.8(6), and `scaledRho` agrees under `l` after
projection to the split component.
