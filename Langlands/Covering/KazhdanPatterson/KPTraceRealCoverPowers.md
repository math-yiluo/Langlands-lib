# Spin powers in arithmetic coordinates

`RealSpinCover.pullback` transports a spin cover along a topological group
isomorphism. The projection is precomposed with the isomorphism, while the
triangular and compact lifts are followed by its inverse. This preserves
the covering property and identifies the two kernels. In particular
`KPTraceCoverData.realPlaceSpinCover` transports `realSpinKPModel` to the
arithmetic double cover at a real place. Its projection is the arithmetic
projection followed by `realLinearModel`, and the two scalar lifts agree
under `realPlaceRootsEquiv`.

The scalar action on a positive spin radial function coincides with the
inverse coefficient character. Indeed, for a nonidentity element of the
square roots of unity, both its real image and its image by the inverse
faithful character square to one and differ from one. Each is therefore
minus one. This proves `realPlaceSpinCover_genuine` using the scalar action
on spin coefficients.

`RealSpinCover.spinPower_compact` combines the scaled power identity and
compact symmetry of the two-factor member for any positive scale and any
right invariant Haar measure under the stated topological hypotheses.
The pullback allows this result to be used with the measure on the
arithmetic group itself.
