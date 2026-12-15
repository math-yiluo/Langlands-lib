# The full compact Levi normalizer on the wall

`IsFullCompactCartanAction` says a linear endomorphism of a Cartan algebra
is the restriction of conjugation by an element of the full maximal compact
subgroup. Such a restriction is injective, hence bijective in finite
dimension. This definition allows the group to be disconnected.

Under the adjacent chamber hypotheses of `CayleyLeviOrbit` and connectedness
of the ambient group, `mem_wallLeviActions_iff` identifies `wallLeviActions`
with precisely these actions on the compact Cartan of the norm-one Levi.
In particular `wallKernelSum_eq_actions` uses the entire set of actions,
with each action counted once.

One inclusion follows by inverting the representatives from
`CayleyLeviRotation`. For the converse, write $J$ for the embedding of the
Levi Cartan $B$ and $N$ for the compact normal. If $g$ represents an action
on $B$, then $\operatorname{Ad}(g)$ carries $JB$ onto itself. Its image of
$N$ commutes with a point of $JB$ regular for the compact roots, obtained by
interpolating the adjacent chambers. This image lies in the compact Lie
algebra, so `mem_cartan_of_commute_of_compactRegular` places it in the
inverse Cayley Cartan. Invariance of the trace form preserves orthogonality
to $JB$. Negative definiteness then forces the image to equal $N$ or $-N$.

Thus $g$ preserves the inverse Cayley Cartan. Connectedness puts $g^{-1}$
in the group defining the ambient compact Weyl quotient. The inverse action
of its class agrees with the action of $g$ because the discrepancy
centralizes the compact Cartan subgroup and hence fixes its Lie algebra.
The sign of the normal places the class in the wall fiber. Restricting its
inverse action recovers the given endomorphism of $B$.
