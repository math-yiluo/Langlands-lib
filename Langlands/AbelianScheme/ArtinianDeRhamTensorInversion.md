# The two negative inversion signs in degree-two tensor cohomology

For two abelian schemes over a local Artinian rational algebra, choose
finite affine covers with involutive chart assignments for inversion.
Each negative eigensubcomplex computes the full first relative de Rham
cohomology and has a homotopy model with zero degree-zero term and zero
differential out of degree one. The degree-two Künneth isomorphism for
these models identifies the tensor of the first de Rham modules with
the degree-two cohomology of the tensor of the eigensubcomplexes.

The inclusion into the tensor of the original exterior Čech totals
identifies this cohomology with the submodule on which both factor
involutions act by \(-1\).

`deRhamH1TensorIso_negativeInversions_tmul` evaluates the isomorphism on a
pure tensor \(x\otimes y\). There are one-cocycles \(X\) and \(Y\)
representing \(x\) and \(y\) such that the image of \(x\otimes y\),
viewed in the degree-two cohomology of the tensor of the two totals, is the
class of the included tensor of the total one-cycles of \(X\) and \(Y\).
These cocycles come from cycles of the negative eigensubcomplexes that
represent the preimages of \(x\) and \(y\). The Künneth isomorphism takes
the tensor of their classes to the class of their tensor
(`lowDegreeTensorCohomologyIso_homologyπ`), and the inclusion of
eigensubcomplexes is compatible with that tensor of cycles
(`tensorDegreeOneCycles_cyclesMap`).
