# Localized convolution approximation on a finite central covering

`CoverLocalizedAveragedConvolutionStatement` applies on a finite central covering of the adelic points of a smooth affine group over a number field, with its archimedean differential commutator. For a finite Borel measure \(\nu\) on a compact subgroup \(B\), the two continuous weights \(a,b\) reproduce each function \(f\) in the finite family through \(\int_B a(k) f(xk)\,d\nu(k)=f(x)\) and \(\int_B b(k) f(xk^{-1})\,d\nu(k)=f(x)\). Right convolution by the twice-averaged kernel approximates the family uniformly on a specified compact set. The test function from which that kernel is formed vanishes outside the inverse image of a prescribed open finite adelic subgroup.

Joint continuity of right translation and compactness give one identity neighborhood in which all the translates are uniformly close to their original functions. A normalized nonnegative kernel supported there gives the same bound after integration. The extra support restriction is obtained by intersecting the neighborhood with the inverse image of the finite subgroup.

The right kernel average acts by an input average, which fixes the family. The left kernel average acts by an output average. To bound its error, apply the localized approximation on the product of the specified compact set with the compact subgroup and integrate the resulting bound against the absolute value of the left weight.

This is the compact approximation step behind the finite convolution model for Bernstein–Lapid (8.2a), using the approximate identity of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*, I.4.5, p. 61.
