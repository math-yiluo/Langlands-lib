# The Weil formula on an integer degree window

Let $o:E\to\mathbb Z$ be a continuous homomorphism, written additively in the
target. For a subgroup $J$ with measure $\mu_J$, `degreeWindowVolume` is the
measure in $J$ of $D=\{x:0\le o(x)<m\}$. This generalizes the determinant
window in `Langlands.BaseChange.EllipticTorusWindowVolume` to groups such as
finite central covers, where a lift of a scalar need only become central after
taking a power.

The volume is positive for $m>0$ and a measure positive on open sets. Suppose
$J$ contains $z$ of degree $m$. For a left invariant measure the set of $j$
with $jx\in D$ has this same volume, since changing the starting degree gives
another fundamental domain for the powers of $z$. This is an application of
`BaseChange.measure_inter_degreeWindow_eq`.

For a closed subgroup of a second countable locally compact Hausdorff group,
`IsCompatible.map_restrict_degreeWindow` computes the pushforward of the
restricted ambient measure to $J\backslash E$ under Weil compatibility, with
subgroup measure also right invariant and both group measures finite on
compact sets. In the nonnegative Weil formula for the indicator of the window
intersected with the inverse image of a measurable set, the latter condition
is constant on each coset. The inner integral therefore contributes precisely
the subgroup window volume times the indicator on the quotient.
