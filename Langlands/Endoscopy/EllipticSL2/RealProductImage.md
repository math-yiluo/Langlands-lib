# Image of the real product transfer with finite tests

Fix a number field, a nonempty finite selection of distinct real places,
a global nonsquare $d$ that stays nonsquare at each selected place,
and a finite set $S$ of finite places. Take nonzero real character and
pinning parameters, Borel Haar measures on the real groups and Haar
measures on the real norm-one tori. For an open region $W$ in the finite
coordinate space let $w$ range over local norm-one tuples in $W$ and $z$
over all tuples of points of the selected real tori.

For a finite complex combination $q$ of pure torus products, `torusValue`
evaluates the sum of the products of the finite test at $w$ and the
real torus tests at $z$. `exists_regularAgreement_iff` says that some
finite combination of group products agrees with $q$ on the regular
rational rows exactly when

$$
  q(w,z^e)=q(w,z) \qquad\text{for all }w,z,e.
$$

Here $e$ is a Boolean choice at each real place and `invertAt` inverts the
coordinates it selects. Invariance concerns the evaluated sum. Different
terms can cancel, and the conclusion does not identify the two formal
combinations. The criterion includes singular tuples at the real and
finite places. It also covers the vacuous case of no finite tuple in $W$.

## From regular rows to all local evaluations

`regularAgreement_iff_torusValue` requires only a measure on each torus
in addition to the group Haar measures. The real transfer keeps the finite
test. Its evaluation on the localizations of rational regular points is
`groupRows` by `groupRows_eq`. For any $w,z$, `interpolate_local` and
`interpolate_factor` express their product evaluation on any finite family
by a linear combination of regular rational evaluations. Applying this
interpolation to the two sums gives equality at every $w,z$. Restricting
back to the rational rows gives the converse. Each transferred real test
is inversion invariant by `testTransfer_inv`, which proves necessity.

## One choice of source for every sum

The construction uses `mem_range_realTransfer` from `RealImage`.
The function `evenPart` averages a torus test with its
inverse pullback. In real ellipse coordinates inversion changes only
the sign of the imaginary coordinate, so the average has a smooth
extension and compact support. `exists_evenSource` chooses group tests
mapping to these averages, leaving the finite test unchanged.

Expanding the product of averages by `Fintype.prod_sum` gives
`ev_evenPart`. The weight for each choice $e$ is the product of a factor
$1/2$ at every real place. These weights sum to one.
`exists_averagedSource` pushes coefficients forward by the chosen map of
pure products, summing coefficients of coincident images. After transfer
the resulting evaluation is the weighted average of $q(w,z^e)$ over $e$.
Consequently `exists_uniformSource` supplies one map of pure products
whose pushforward works for every open $W$ and every $q$ satisfying the
criterion there. This is a statement about products with an unchanged
finite test. It does not construct a global automorphic test function or
assert simultaneous transfer to other endoscopic data.
