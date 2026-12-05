# Central averaging of left-finite Harris tests

`harrisLeftFiniteCentralAverage` proves `HarrisLeftFiniteCentralAverageStatement`.
The test is averaged over the compact norm-one centre against the inverse central character.
`HarrisCentralAverage` supplies smoothness, compact support on the norm-one group and equality
of the integrated operators for this average. Covariance on the full centre follows by writing
each central element as the product of a positive scalar and a norm-one central element.

Every function in the finite span of the left translates of the original test is continuous.
Averaging defines a linear map on this span because all the weighted translates are integrable
on the compact centre. Central translations commute with the left translations, so the left
orbit span of the averaged test lies in the image of this finite-dimensional linear map.

`RealRepresentation.continuous_centralCharacter` derives the continuity needed for averaging
when the inverse character acts on a Harris representation. Taking the matrix coefficient at one
nonzero Hilbert vector recovers the scalar of the central action as a continuous function.
