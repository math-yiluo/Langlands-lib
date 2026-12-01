# Cohomology of the tensor of two cochain eigensummands

Let two nonnegative cochain complexes of modules carry involutions.
Assume \(s^2=1\) and \(2c=1\) in the coefficient ring. Each factor
has a cochain projection \(c(1+s\sigma)\) onto its eigensubcomplex.
The maps on the total tensor are linear in a map on either factor,
as seen on the included pure tensors.

The tensor of the two eigensubcomplexes is a retract of the ambient
tensor complex. On cohomology its image is fixed by each of the two
factor projections. Conversely, an element fixed by both projections
is fixed by their composite, which is the projection of the tensor
retract. The separate polynomial identities identify these two fixed
submodules with the two eigensubmodules on cohomology. The inclusion
therefore gives an isomorphism onto their intersection.

`tensorDegreeOneCycles_cyclesMap` records the naturality of the tensor of
degree-one cycles. For cochain maps \(f\) and \(g\), the cycle map of their
tensor sends the tensor of two degree-one cycles \(x\) and \(y\) to the
tensor of the cycles \(f(x)\) and \(g(y)\).
