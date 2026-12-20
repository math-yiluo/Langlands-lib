# Local components of a cutoff coordinate

Write $z$ for `cutoffCoordinate`, the evaluation of the Iwasawa height on a character divided by its value on the cutoff direction. For each place $v$, `placeCutoffCoordinate` is the continuous real function $z_v(x)=z(\pi_v x)$, where $\pi_v$ retains only the component at $v$. This normalization uses the same direction at all places.

For an Iwasawa compact subgroup $K$ which is maximal compact, `hasSum_placeCutoffCoordinate` gives
$$\sum_v z_v(x) = z(x).$$
Indeed, $z$ is right $K$-invariant. Its composite with the map from the adelic minimal parabolic is additive under multiplication by the character logarithm formula and additivity of the passage to the real torus space. For any continuous real function on this parabolic with that additivity property, the sum over a finite set of places equals the function evaluated at the corresponding truncated point. The truncations converge to the original point. Writing $x$ as the image of a parabolic point times an element of $K$ now suffices, since each $\pi_v$ preserves $K$ and commutes with the parabolic map.

For $G$ locally of finite type, `eventually_placeCutoffCoordinate_eq_zero` shows that only finitely many places contribute on any given compact subset of the adelic group. This follows from uniform membership of its single components in $K$ away from finitely many places and the vanishing of $z$ on $K$. These identities separate the heights entering the split orbital weight.
