# Dimensions of the restricted adjoint blocks

Fix a standard classical Levi and a parameter with the prescribed component
character and compatible twist. For a positive restricted weight β, the
dimension of the adjoint constituent at β is the number of absolute root
lines over β. This is `ClassicalAdjoint.constituent_rank`, obtained by
counting the vectors of `rootFibreBasis`.

For a bounded real or complex Weil parameter, `RelativeGrading.realModelAt`
and `complexModelAt` take the compact presentation of each weight before
forming a wall spectrum. For β in the first positive set of the path,
`real_rank` and `complex_length` transfer the dimension equality to the
real block rank and the length of the complex character list, respectively.
The real rank counts a character once and an induced block twice.

When the split centre is the entire lattice, evaluation on the coordinate
axes proves injectivity of restriction. Every positive fibre then contains
exactly one root. The resulting rank forces both presentations to consist
of a single character, by `real_single` and `complex_single`. Boundedness
gives zero real part of its exponent. The imaginary part may be nonzero.
