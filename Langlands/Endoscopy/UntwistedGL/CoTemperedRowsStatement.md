# Descent through the row quotients

`CoTemperedRowsStatement` is a conditional step toward the co-tempered
case of [AGIKMS, Theorem 3.5.1, p. 78](https://arxiv.org/abs/2410.13504v3).
It uses the standard projections of §3.3 and the two rightmost rectangles
of the comparison in §3.4, with an ordinary permutation of rows and no
outer automorphism. The statement allows general strict tempered rows
whose reversal images are unitary row quotients. In particular, the
centered rows in §3.3 are the intended application.

Write $B$ for the outer block shape, $S_i$ for its refinement in row
$i$, and $v_i$ for the strictly decreasing real exponents in that row.
The blocks $\delta_{ij}$ are admissible, irreducible and tempered. Fix
regular normalized presentations $Q_i$ of the reversals at $v_i$.
The outer inducing blocks $J_i$ are their images. `PermutedRows` requires
the permutation $\sigma$ to preserve the shapes and exponents. The primed
blocks and presentations are the reordered ones, transported to those
same shapes. Thus the primed images have the actual permuted quotient
models, including the correct quotient maps.

Let $r$ read the flattened blocks in weakly decreasing order of the real
exponents. For isomorphisms $e_{ij}$ from the primed tempered blocks to
the original ones, impose `LeviNormalized` on the reordered tensor for
$r^{-1}\operatorname{refinedPermutation}(\sigma)r$. This fixes the
Whittaker normalization **before** descent. The statement assumes the
equal-exponent theorem and concludes that the $e_{ij}$ descend uniquely
along the row quotient maps. With the resulting block identifications
$b_i$, the normalized operator for $\sigma$ on induction of the $J_i$
exists uniquely and gives the identity after composition with induction
of $b$. This is equality of maps in the `BlockIdentity` sense, with the
same character, self-dual measure and normalizing factors at both levels.

This reduction does not assert existence of the normalized fine block
isomorphisms or identify their descent with an independently normalized
isomorphism of the outer Levi. Those comparisons require separate arguments.
