# Selected-place comparison for an adjacent normalized intertwiner

Over a number field \(K\), let \(s\) exchange adjacent indices \(i,j\) and
put \(z=n(\nu_i-\nu_j)\), where \(n\) is the cover degree. Fix a
nontrivial continuous unitary additive character of \(\mathbb A_K/K\)
and use its actual local components. The finite Tate factors use
supplied self-dual Haar measures for those components. The infinite
Tate factors use the self-dual measures for the corresponding real and
complex scales. Let \(S\) be a finite set of finite places containing
the supports of the additive conductor and the multiplicative conductor
of the root-power Hecke character for \((i,j)\). Write \(P_S\) for the
partial spherical factor, \(D_S\) for the reciprocal L-factor product
at \(S\) and all infinite places, and \(E_S\) for the Tate epsilon
product at those places. The infinite factors use the prescribed
presentations of the root-power character, and the functional equation
also uses prescribed presentations of its inverse.

`kpNormalizedFlatAdjacentSelected` takes a normalized intertwining family
\(N\) for a supplied adelic measure, an Eisenstein character and
exponent with root-power Hecke characters, and a flat Borel family
\(F_\nu\) based at an element of `kpEisensteinSections`. Fix an evaluation
point \(g\) and a scalar function \(H\) holomorphic on the source strip.
The comparison assumes that on a sufficiently far right part of the
dominant chamber, the ordinary integral for \(F_\nu\) at \(g\) is
\(b_K^{-1}P_S(z)J(\nu)\) and \(H(\nu)=D_S(z)J(\nu)/D_S(z+1)\) for a
supplied function \(J\). Here \(b_K\) is the archimedean lattice
covolume `kpSelectedPlaceCovolume`. The conclusion is
\(N_s(F_\nu)(g)=b_K^{-1}E_S(z)H(\nu)\) on the whole source strip.

The proof uses `kpHeckeSelectedCompletion` to choose the completed
L-functions with the required ramified and archimedean data. For an
adjacent transposition the defining equation of \(N_s\) has just one
inversion factor. Perturbing a far-right parameter along a direction on
which \(z\) varies finds an open neighborhood where both completed
factors are analytic, the reflected factor is nonzero, and the functional
equation holds. The Euler quotient and Tate reflection then give the
claimed comparison after cancellation of the reflected factor.
Holomorphy and the identity theorem extend the comparison across the
convex strip.
