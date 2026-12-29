# Constancy of the product of depth-zero lattice masses

`Langlands.Endoscopy.Weighted.Facet.latticeMassProduct` proves
`LatticeMassProductStatement` from `FacetGradeKernelVolumeInputs`. The argument
below is a deduction from the Library's reduction, transport and split chart
results. It works with any coordinate system of the realized normalized chart
and any additive Haar measure on its rational Lie algebra, under the stated
rank and residue characteristic hypotheses.

Write \(L_v\) and \(S_v\) for the depth-zero and strict depth-zero lattices at
a position \(v\), and put \(d_v(a)=-v(a)\) for the cut at a root \(a\).
Reduction maps \(L_v\) onto the finite grade \(G_v\) with kernel \(S_v\).
Inside \(G_v\), `LatticeMass.rising` defines \(H_v(x,y)\) by requiring the
toral coordinate to vanish and allowing root coordinates only where
\(d_x(a)<d_y(a)\).

## Comparing two indices in one grade

Suppose \(v\) belongs to the closure of the cell at \(x\) for the grid of
coordinate valuations. `LatticeMass.product_of_closure` uses
`Chart.Coordinates.Gridded.closureAt` to compare the two reductions.

* Projection in \(G_v\) onto \(H_v(v,x)\) is additive and onto. Indeed,
  transport adds the same shift to both cuts, so retaining just these
  coordinates preserves the grade conditions. For an element of \(L_v\),
  its reduction projects to zero precisely when the element lies in \(L_x\).
* The preimage in \(L_v\) of \(H_v(x,v)\) is \(S_x\). To see this, the
  vanishing on roots with \(d_v(a)<d_x(a)\) first gives membership in
  \(L_x\). On this lattice reduction at \(x\) retains just the coordinates
  at unchanged cuts, including the toral part. Their vanishing is exactly
  the remaining condition for membership in \(H_v(x,v)\).

Thus \(S_v\subseteq S_x\subseteq L_x\subseteq L_v\). Applying
`measure_eq_card_mul_of_surjective` to the projected reduction and to
reduction restricted to \(S_x\) gives
\[
 m(L_v)=|H_v(v,x)|\,m(L_x),\qquad
 m(S_x)=|H_v(x,v)|\,m(S_v).
\]

## Counting opposite root coordinates

`LatticeMass.card_rising_le` constructs an injection from \(H_v(x,y)\) to
\(H_v(y,x)\). For each \(a\), choose the opposite root \(-a\), which is
unique and commutes with transport. Choose the integer bracket coefficient
\(n_a\) for the ordered pair \((a,-a)\) using
`exists_bracket_normalized_opposite` and a split model normalized by the
same words. Its image in the algebraic closure of the residue field is
nonzero. Send \(z\) to the vector with toral coordinate zero and root entries
\[
 z'_a=(n_a z_{-a})^{-1},
\]
where the inverse of zero is zero. This reverses the support inequality
and preserves the required vanishing when the denominator of the cut is
divisible by the residue characteristic.

For a tame operator \(\tau\), let \(r_a\) be its residue factor and
\(\lambda(d)\) its inertia multiplier. `Chart.Realizes.residue_opposite`
gives \(n_a=r_a r_{-a} n_{\tau a}\). The multipliers at \(d\) and \(-d\)
multiply to one by `TransportGeneration.multiplier_add` for tame denominators,
and both are one otherwise. With \(d=d_v(a)\), the transport equation for
\(z_{-a}\) therefore gives
\[
 n_a\,\tau.\mathrm{gamma}(z_{-a})
   =r_a\lambda(d)\,n_{\tau a}z_{-\tau a}.
\]
Taking inverses yields the required transport equation for \(z'_a\), since
the field automorphism fixes integer coefficients. Each entry of \(z\) is
recoverable because taking opposites is involutive and \(n_a\) is nonzero.
This counting argument needs no additivity of the injection.

Interchanging \(x,y\) gives the reverse cardinal inequality. In the two
measure identities the factors are consequently equal. Passing to real
masses and rearranging factors proves the claimed product equality for
the incident positions.

## Joining arbitrary positions

`denominatorStatement` supplies a common grid for the coordinate valuations.
`NoCrossing.subdivide` divides the segment into steps on which a strict
comparison of shifted grid values at one end holds weakly at the other.
The midpoint of each step satisfies the affine position equations. Comparing
each root with the zero toral shift shows that both endpoints lie in the
closure of the midpoint's cell. Apply the incident comparison twice per
step and compose the equalities along the subdivision.
