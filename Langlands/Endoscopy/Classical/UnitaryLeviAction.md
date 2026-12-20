# Action of the Jacquet representative on the unitary Levi

In `Langlands.Endoscopy.QuasiSplitUnitary`, take `F E : PadicField p` (possibly in different universes), an algebra structure and a quadratic extension instance on their carriers, and `IsScalarTower (Padic p) F.Carrier E.Carrier`. Let `b : SplitBC.Family` specify the parity and `c : EvenOrthogonal.Cuts n` the flag. The ambient dimension $d$ is `SplitBC.size b n`.

`standardLeviEquiv F E b c` is the [topological product isomorphism](UnitaryLevi.md) for the nonidentity automorphism $\sigma$ of $E/F$, applied to `(standardParabolic F E b c).M`. Write $m(a,h)$ for its value at a tuple of linear blocks $a$ and a smaller unitary matrix $h$. Let $w$ denote `(jacquetCell F E b c).long`, the [pinned lift](UnitaryWeyl.md) of $w_0^G w_0^M$. Then

$$
w^{-1}m(a,h)w = m(\theta(a),h) = w m(a,h) w^{-1}.
$$

The two identities are `long_inv_conj_standardLevi` and `long_conj_standardLevi`. The first is in the order used for the action on inducing representations. Here $\theta$ is `linearTwists F E c`, a continuous group automorphism with square one. On the factor of width $q$ it is `glTwist` for $\sigma$ in dimension $q$. In zero-based indices,

$$
\theta(A)_{ij} = (-1)^i(-1)^j\,\sigma\big((A^{-1})_{q-1-j,q-1-i}\big).
$$

In particular the sign convention is the one for which `Endoscopy.upperTwist_adjacentUnit` sends a simple root element to the reversed simple root element with conjugated parameter. The middle unitary group is fixed pointwise. The calculation is uniform in the cuts, parity, ramification and residue characteristic.

## Proof

The long permutation reverses each block and then reverses all coordinates. For a cut $k$ whose block starts at $s$, `longPerm_blockPos` shows that $s+i$ goes to the reflection of $s+(q-1-i)$. The proof uses the formula for `blockReverse` and the fact that it maps both endpoints into the same block to determine its offset. The target index is $d-k+i$.

By `long_exponent`, the signs of the Tits lift agree at any two coordinates in the same block. `long_inv_conj_entry` applies `NormalizedIntertwining.titsLift_conj_entry` to the inverse conjugate and cancels these two signs. The result simply reads the entries at the permuted coordinates. The support condition `long_isReversing` puts the conjugate back in the Levi, so it suffices to extract the left and middle blocks with the inverse product isomorphism. On the left, `Levi.insertBlocks_right` supplies the displayed formula after the two extra signs $(-1)^{d-k}$ cancel. Each middle coordinate is fixed by `SelfDualBlocks.longPerm_eq_self_iff`. The identity for forward conjugation follows by applying the first identity to $\theta(a)$ and using `linearTwists_involutive`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The convention for Weyl action is in §1.7 pp. 23–24, the Jacquet representative in §1.8 p. 27, the Levi factors in §1.10 p. 29 and the unitary pinning in Appendix A.3 p. 142. The action formula is a matrix calculation from those conventions.
