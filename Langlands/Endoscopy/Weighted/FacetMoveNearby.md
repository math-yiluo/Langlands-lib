# Perturbing both positions of an apartment move

`Wild.Adjustment` records the comparisons needed to apply the small perturbation argument of `FacetWildNearby` at two positions simultaneously. Write $s_v(a)$ for the shift of a root or toral block at $v$. For every pair of blocks $a,b$, each weak inequality between a grid value in $e^{-1}\mathbb Z$ and
$$
s_{v'}(a)-s_{w'}(b)
$$
must also hold with $v,w$ in place of $v',w'$. This is the `CutClosure` condition `near`. On every edge of every `Link` from $v$ to $w$, `matchOn` requires the displacements to agree, so the two differences are equal. `Adjustment.congr` allows the new points to be replaced by any points with the same respective root values.

## Finding nearby positions

`nearby_pair` assumes the rank and prime bounds, a positive grid denominator, positions for two transports with tame shifts, and a link in each direction. It obtains displacements $x,y$ from `aligned` and uses the same rational parameter $\delta$ at both ends. For each pair of blocks the perturbed difference is the original difference plus $\delta(s_y(b)-s_x(a))$. The local cut comparison of `FacetNearbyProof` applies to this expression for all sufficiently small parameters. Finiteness gives simultaneous comparisons for all pairs. Agreement on links survives scaling. This proves `eventually_adjust`, which is used in both directions.

Choose $\delta=1/(m+1)$ sufficiently small by `small_inv`, with $m$ divisible by every root denominator of $x,y$ and $p$ prime to $m+1$. The transport index permutations preserve the displacements by `Link.index` and the loop property at $v$, and by invariance at $w$. Thus the new points satisfy their respective position equations. For each root the identity
$$
v-\delta x=(v-x)+\frac{mx}{m+1}
$$
expresses the new value as a sum of tame rationals since $mx$ has integral root values. `tame_step` gives this argument for both ends. The result concerns tameness on the specified roots only.
