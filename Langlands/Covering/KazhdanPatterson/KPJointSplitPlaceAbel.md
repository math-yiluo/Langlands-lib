# The place weights in triangular coordinates

Let $s=(a,d)$ be an ordered regular split pair over the number field $F$.
Write $r=a/(a-d)$, $R=\operatorname{diag}(r,r^{-1})$, and let $w$ exchange
the two basis vectors. For $(x,k)$ in the adeles times `jordanCompact`,
`splitAbelBase` represents the translated `splitAbelOrbit` by
$B=U(rx)k b_1$, with $b_1$ the norm-one part of the right translation.
Write $z_v$ for the place contribution to the simple coroot height. The
choice in `placeAbelWeight` is
$$
W_v(s,x,k)=z_v(B)+z_v(RwB).
$$
The bottom row of $RwU(rx)$ is $(1/r,x)$. This motivates moving the
rational coroot into the second height.

The construction combines `KPJointSplitOrbital` with `KPRankTwoPlaceWeight`.
In `placeAbelWeight_eq`, `placePart_diagonal` and `cutoffCoordinate_diagonal`
show that this weight equals the local two-flag weight on the translated
orbit plus $z_v(R)$. These corrections have sum zero by
`hasSum_placeCutoffCoordinate` and the product formula for each principal
idele. Thus `hasSum_placeAbelWeight` recovers the global orbit weight for
any maximal compact satisfying the Iwasawa hypothesis and the given
bijectivity hypothesis on restriction to the torus.

For a continuous compactly supported complex kernel $g$ and any Borel
measure finite on compact sets, `placeAbelIntegral` integrates $W_v g$.
The continuous images of the closed support under $B$ and $RwB$ are
compact. Applying `eventually_placeCutoffCoordinate_eq_zero` to both
images gives one finite set of contributing places for this pair and
kernel. `finite_placeAbelIntegral` proves finite support and the sum
identity for the integrals by integrating the resulting finite sum.
