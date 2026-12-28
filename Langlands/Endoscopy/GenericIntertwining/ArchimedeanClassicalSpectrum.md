# Wall spectra and the central value for classical parameters

`ArchimedeanClassical.WallGrading` gives the data for placing two signed
paths on the same real arrangement. The paths are for dual weights $P$ and
reduced roots $T$. Their two `Path.Rays` assignments must detect the positive
sets of the base chamber and the next two compact labels. The input also
specifies one positive integer degree per weight and one nonzero real
normalization per trace axis. The sign and grading data are inputs to this
calculation. It does not identify the degrees for a particular parabolic.

For a parameter $J$ with relatively compact image on every weight, choose
any presentation of each $J.V(β)$. Such choices are available from
`Parameter.realPresentationsOfCompact` and
`Parameter.complexPresentationsOfCompact`. The constructions `realSpectrum`
and `complexSpectrum` use the blocks of these presentations with the
exponent condition proved in `ArchimedeanCompactBlocks`. They group the
terms by the weight directions on the positive side and extend by duality.
Both spectra have trace axes by `RootSpectrum.graded_traceAxes`. With
character parameter $t$ and positive scale $r$, the return scales are
self-dual if $r^2=|t|$ over the reals or $r=\lVert t\rVert$ over the complexes.

For the central calculation assume that the starting Levi is standard,
that `ClassicalWeight.Realizes` holds for $P$ and the split-centre element
$x$, and that `ClassicalFold.Realizes` holds for an absolute path and $T$
with the same two signed transformations and Levis. The real case requires
`ClassicalFold.Form` and uses the real component character. The complex
case requires trivial action on the lattice and uses the trivial character.
In both cases the return scalar is the multiplicative value of
`J.torus x.val`. This calculation alone needs only $r>0$.

Indeed, `WallGrading.constants` groups inverse lambda factors by the reduced
root directions. Use `realLambda` for the real case and the constant one
for the complex case. The presentation intertwiner identifies the determinant
of each weight with the determinant of its Weil model at $j$ or $-1$.
`ArchimedeanDual.det_realModel` and `det_complexModel` identify the latter
with the block product at minus one. Thus `Rays.graded_returnScalar` gives
`Parameter.returnValue` exactly. Applying `Parameter.real_returnValue_eq`
or `Parameter.complex_returnValue_eq` proves `real_central` and
`complex_central` respectively.
