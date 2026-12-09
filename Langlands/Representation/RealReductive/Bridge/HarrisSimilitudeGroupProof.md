# The group comparison for the Harris real similitude group

`harrisSimilitudeGroupBridge` proves `HarrisSimilitudeGroupBridge`. The
identification of the stabilizer with the centralizer of the Kottwitz
homomorphism comes from Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §1, p. 654. The
positive split component is the one used for covariance in §3, p. 658.

The split component lies in the centre and hence in the Harris stabilizer.
Normalization by the positive scalar of value `√|ν(k)|` leaves a point of the
stabilizer with multiplier of square one. The compact bridge places this
normalized point in the Cartan compact subgroup.

Inside that compact subgroup the intersection with the Harris stabilizer is
the multiplier-one fibre. The proof uses
`normOneCompactStabilizer_eq_inf_multiplierKernel` in the norm-one group.
Every Cartan fixed point has multiplier `1` or `−1`. If an element of
multiplier `−1` exists, right multiplication by it sends every point of
multiplier `−1` into the multiplier-one fibre. The relative index therefore
divides `2`, which gives both bounds in the stated index comparison.

The rank alternative makes the real multiplier positive when `n ≥ 3` or
there is a second real place. Thus a point of multiplier `−1` requires
`n = 2` and a single real place. For a Cartan fixed point of multiplier `−1`,
the formula for the Cartan involution gives `x h₀(i) = h₀(−i) x` for its
underlying unit `x`. Since `h₀` is a real algebra homomorphism, the relation
extends to `x h₀(z) = h₀(conj z) x` for all `z`.
