# Regrouping chamber expansions on regular face slices

An offset admits a point of the open minimal chamber on its translated
face split part exactly when all the vanishing simple roots are positive
at the offset. In that case, adding a sufficiently large multiple of
the face's regular element makes every active simple-root value positive
too.

Restrict an ambient coefficient polynomial to the translated face split
part and multiply it by the complementary exponential factor. Affine
substitution preserves the degree bound. Restriction of the normalized
exponent separates off the face exponential, since the ambient half-sum
of positive roots restricts to the half-sum on the face. Within a fiber
of exponent restriction, the face exponential is common and nonzero.
Absolute convergence of the chamber series therefore gives absolute
summability of the weighted polynomial evaluations on the nonempty
open portion of the slice. Interpolating there sums each fiber as a
polynomial with the same degree bound.

`regularFaceRegrouping` assigns these polynomials to the restricted
exponents. On the portion of the slice in the open chamber, absolute
regrouping recovers the original function. Its exponent support is
contained in the restriction of the ambient support. This implements the
regrouping on regular slices used in Casselman–Miličić, *Asymptotic
behavior of matrix coefficients of admissible representations*, §6.
