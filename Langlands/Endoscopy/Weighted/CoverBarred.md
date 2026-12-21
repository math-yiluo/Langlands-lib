# From the common cover to the barred Lie rows

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 154–155, puts the factors on a common Lie algebra. In the comparison
of §§6.1–2, pp. 158–160, the transferred expression is written in
terms of ordinary weighted Lie integrals. This module gives sufficient
geometric and normalization data for that change of presentation.
It uses the Lie realization of `CompactLieData` at a single parameter.

## Character

`MatchedFamily.mem` lifts a given label through one twist, which exists
by positivity of the number of twists. Its Lie transporter maps to a
transporter in the common orbit by `OrbitTransport`. In particular the
common representative is rational and in the specified geometric orbit.

On a face with nonzero coefficient `OrdinaryOrigin` specifies a rational
origin of factor one, a cocharacter representation, an identification of
the torus cohomology with the torsion coinvariants, and a fixed dual
point $\kappa$. The common character is required to be the pullback of
the restriction of $\kappa^{-1}$. In these coordinates the ordinary
character in the Lie realization must be the weight on the positive
transporter cocycle from that origin. The translated representative
need only be rationally conjugate to the labelled point. `factor_at_newBase`
then gives the factor at the translate, and `factor_of_orbit` gives its
value at the labelled point. This proves `OrdinaryOrigin.factor`.

## Faces, measures and sums

`BarredSpaces` identifies the indices of the barred Levis with the
cover faces and gives a real linear isometry taking the four subspaces
of the cover determinant to $a_M,a_G,a_R,a_L$ in the Lie diagram.
The isometry may have proper image. `dDescent_mapSub` gives equality
of the coefficients, including when the determinant vanishes.

`BarredCharts` adds a bijection of the rational classes for each Levi.
On nonzero faces it gives the character coordinates above and the
`LieDescentRow.Coordinates` comparing the group and Lie actions, lattices,
points, quotient measures, real volumes and parabolic vertices. The term
comparison of `RowIdentification` and reindexing preserve the group-class
fibres and the averaging degree.

In `barred_descent` the compact unit volumes on the original stabilizers
give agreement across twists. `matched_descent` supplies the cover
measures and the normalized grouping. Applying `BarredCharts.groups`
to these choices proves `LieDescentRow.Groups R.barredRow (Q.transferTerm q)`,
the transferred part of `CompactRegular.Descends` for $R$ the main datum.
This result assumes the geometric descent inputs of `matched_descent`,
absolute normalization of the matched family and the availability of
the charts for the normalized measures. It uses neither of the Lie
identities and does not establish the auxiliary expansions.
