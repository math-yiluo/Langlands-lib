# The discriminant and conductor sum on the twisted Hitchin base

`Langlands.Ngo.Hitchin.CameralDiscriminantSumStatement` gives the local sum
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 4.9.4
and Proposition 4.9.5 (pp. 69–70), for the number `cameralDelta` computed
from normalization. The local terms use the Lie quotient and the conductor
of §§3.7–3.8 (pp. 47–49). Identifying this number with the dimension of
the Picard stack kernel, or with an affine rank, requires a separate
geometric comparison.

Let \(X/k\) be a smooth, quasi-compact, geometrically connected curve.
Use a reduced root datum with finite index set and finite free lattices
in good characteristic. The data include the toral twist and dilation,
a finite étale presentation of the outer torsor with compatible deck
and Weyl coordinates, and a line bundle \(D\). The Weyl action on the
twisted space preserves the cover and agrees in line frames with the given
action before twisting. Take a geometric point \(b\) of the generically
regular locus of a family of sections, with algebraically closed field
\(\Omega\). Write \(p\) for the specialized section and \(\Delta\) for
`cameralDelta` at \(b\). There is no lower bound on the degree of \(D\).

At each \(\Omega\)-point \(x\) of the curve, `IsSectionArc` requires
a formal coordinate disc centred at \(x\), a frame of \(D\) and a section
of the outer torsor over that disc. The map of spectra induced by the
arc \(\alpha_x\), composed with the map from extension of invariant
scalars, must equal the base coordinate of \(p\) in those frames, projected
to the split invariant quotient. The statement asserts that such arcs
exist at all points.

There is a finite set \(S\) consisting exactly of the points where \(p\)
fails to be regular semisimple. For any choice of the arcs above, the
full root discriminant on each arc is a nonzero power series. Its order
\(d_x\) is positive exactly on \(S\). Each local cameral algebra is
finite over \(\Omega[[t]]\). Write \(e_x\) for `Local.lieDefectDimension`
of the arc. There are natural numbers \(c_x\) with `IsArcConductor`
and \(2e_x+c_x=d_x\) at every point. This predicate asserts existence
of a generic cameral lift, freeness and inertia codimension \(c_x\)
for every lift, and the following rank formula. For any affine
commutative group scheme realizing the normalized fixed Weil point
functor, the split rank of its special fibre plus \(c_x\) equals
the rank of the character lattice.

The identities are
\[
 \Delta=\sum_{x\in S}e_x,\qquad
 2\Delta=\sum_{x\in S}(d_x-c_x),\qquad
 2\Delta+\sum_{x\in S}c_x=\sum_{x\in S}d_x .
\]
The local equation makes natural number subtraction exact. Using all
of \(S\) retains points with \(e_x=0\) and \(d_x=c_x>0\) in both
of the last two sums of the third identity. Replacing the total
discriminant order by a degree is a further step.
