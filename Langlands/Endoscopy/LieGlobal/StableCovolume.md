# Common centralizer volumes within a regular stable class

In the first orbital expansion of Waldspurger, *Le lemme fondamental implique le transfert* (1997), §10.9, p. 224, one torus volume multiplies the entire sum over rational orbits in a stable class. `StableCovolumeStatement` isolates the comparison behind this common coefficient.

Let \(G\) be an affine connected reductive group of locally finite type over a number field \(k\), with finite Lie coordinates. Suppose \(X,Y\) are rational Lie vectors satisfying `RegularTorus` and are conjugate over a Galois extension of \(k\). Write \(C_X\) for the stabilizer in the ambient norm-one adelic group, and \(D_X\) for its principal subgroup. Use the same notation for \(Y\).

There is a topological group isomorphism \(E:C_X\to C_Y\) carrying \(D_X\) onto \(D_Y\). For every `LieOrbitalMeasures` at \(X\), one can choose such measures at \(Y\) with stabilizer measure \(E_*\mu_X\) and equal total masses on \(D_X\backslash C_X\) and \(D_Y\backslash C_Y\). Both rational quotients use counting measure on the principal subgroup. The orbital measures use the same ambient Haar measure.

The equality holds in the extended nonnegative reals. It requires neither finite covolume nor a fixed Tamagawa normalization.
