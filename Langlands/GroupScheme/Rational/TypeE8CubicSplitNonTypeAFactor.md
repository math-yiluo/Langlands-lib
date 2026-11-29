# A factor outside type A in cubic splitting of type E₈

`TypeE8CubicSplitNonTypeAFactorStatement` assumes an affine, locally
finite-type, simply connected anisotropic group over a characteristic-zero
field \(k\). A split pinning over a cubic Galois extension has simple roots
numbered by the type \(E_8\) Cartan matrix. The conclusion gives a simply
connected absolutely almost-simple anisotropic group of absolute rank at
most seven over a finite separable extension of \(k\). Its Cartan matrix
has no type A numbering.

`typeE8CubicSplitNonTypeAFactor` uses the long-arm endpoint parabolic of
Lie codimension \(57\) in the split group of Lie dimension \(248\).
The maximal torus has dimension \(8\) because the split group is simply
connected and has eight simple roots. The inequality
\(8^2+3\cdot57=235<248\) gives the strict dimension comparison in
`galoisParabolicOrbitNonTypeAFactor`.

This is the \(E_8\) case of the factor argument in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, Lemma 6.32, printed
pp. 380–381. The finite separable extension arises from realizing one
absolute Cartan component of the descended intersection's derived group.
