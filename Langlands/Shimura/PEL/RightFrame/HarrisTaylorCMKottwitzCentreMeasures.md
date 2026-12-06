# Harris centralizer measures under compact central translation

`StableClassMeasures.centreTranslate` translates every representative of a
semisimple real stable class by a compact central element. The element is
central in the complex group as well. In the complex splitting its
matrix components are scalar and its multiplier lies in an abelian factor.
Multiplication by its inverse gives the inverse bijections of ordinary and
stable conjugacy classes.

The multiplier and the scale of the real representative are preserved.
The slice centralizer is determined by commutation with the original point.
It is the same subgroup after translation. The trace-density subspace is
also the same because each matrix commutation equation is multiplied by a
nonzero scalar. The real Haar and compatible quotient measures can therefore
be transported along the equality of subgroups.

In the definite unitary group at each place, the scalar matrix of the compact
central element is unitary. Multiplying the compact form by these matrices
scales its characteristic-polynomial roots as required. Its centralizer and
trace-density subspace are unchanged, and the transported measure has the
same volume.

`StableClassMeasures.stableOrbitalIntegral_centreTranslate` evaluates the
stable orbital integral in the translated package. On a coset represented
by \(x\), conjugating the translated point by \(x\) translates the conjugate
of the original point. Applying this identity under the transported
integral and using invariance of the centralizer signs gives the integral
of the left-translated function in the original package.

These are real measure comparisons for the stable orbital integrals in
Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §§3–4, pp. 659–660.
