# Maps of the inducing factors

The tensor product of two inducing intertwiners is an intertwiner for the
pair representation of the Levi. The product Whittaker form pulls back
slot by slot, as checked on pure tensors. Parabolic covariance shows that
the same tensor map intertwines the twisted inducing representations
used by the Shahidi source family. `shahidiSourceFunctions_comp_pairIntertwiningMap`
then transports source functions by postcomposition with the tensor map.

`isLeviShahidiLocalCoefficientFor_pullback` applies weak integral naturality
to these function sets and forms, for smooth ambient inducing representations.
The calculation is used when the factors embed into larger induced
representations as in the reduction on pp. 103–104 of Shahidi,
*Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984).
