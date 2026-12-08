# Standard modules as coefficient blocks

`complexStandardModuleBlock` uses the smooth complex standard module as
the space of scalar functions for block induction, including in rank zero.
Its compact and Lie actions on finite vectors are the right translations and
right derivatives of the standard module. The real case uses
`realStandardBlock` from `TemperedDiscreteProductPresentation`.

The polynomial bound follows from the principal-series covariance in
`StandardModule`. An Iwasawa decomposition \(g=a u k\) bounds each
diagonal \(a_i\) and its inverse by a constant times `unitHeight g`,
using `LeviWeightBound`. Each factor in the absolute value of the
normalized inducing character is a real power of \(\lVert a_i\rVert\).
The compact restriction of the smooth function is bounded. Multiplying
these bounds gives the required power of the height.

The standard block is a normalized product of the singleton standard
blocks in its parameter list, with every twist equal to zero. The Levi
shape uses the ranks of the real parameter blocks and uses rank one for
each complex character. `TemperedDiscreteProductPresentation` supplies
irreducibility, admissibility, and the parameter of each singleton. The
proof uses positive weights for the induced real blocks and inverts the
standard-module isomorphisms from `LeviRealStandard` and `LeviComplexStandard`
at zero twist.
