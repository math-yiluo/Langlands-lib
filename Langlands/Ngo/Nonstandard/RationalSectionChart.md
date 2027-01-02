# Simultaneous rational coordinates for a marked Hitchin base

`CameralChartData.rationalSectionChart` constructs coordinates for the
section functor of the twisted characteristic base and for its restrictions
to a finite list of rational formal discs. The curve is proper over the
ground field. The twist and the discs are fixed, and the same chart serves
for all truncation lengths. This is a construction used in the affine
restriction argument of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§8.6.6 and 8.8.7.

A `RationalSectionChart` consists of a representation by an affine space
with coordinates indexed by a basis of a finite dimensional space, rational
disc trivializations with a common finite index type, and linearity of
geometric jet evaluation for every length. Over a finite field, for distinct
centres, `coordinates` descends the evaluation by `ofRationalCharts`.
`ev` computes this linear map on a rational vector by taking the truncated
arcs of its ground-field section. `compatible` identifies its geometric
parametrization with the chosen representation for every prescribed target
and every proof of surjectivity.

The construction starts with a linear presentation by quasicoherent
coefficient modules with finite sections on affines and frames along the
discs. `sectionSpace` represents this functor. `GlobalSectionChart.exists_linear`
chooses coordinates linear in all the coefficient sections. To check
linearity of the geometric jets, `linear_of_frames` uses `tuple_extendChart`
to read each arc directly in the rational frame after extending the
constants. The result follows from `framedTuple_linear`.

For a linear coefficient family, first choose bases of the untwisted modules
on the local spectra of the power series rings. `twistFrames` composes each
basis with the inverse of contraction through a line frame to give a basis
of the corresponding twisted module. `of_family` applies `of_frames` using
coherence of the twists. Finally the weighted linearization of the toral
twist and the tensor formula give the required family. This construction
works for arbitrary twists. Surjectivity requires a separate degree bound.
