# Covariance of normalized Kazhdan–Patterson intertwining values

Kazhdan and Patterson express the global intertwining integral as a scalar
ratio of completed root factors times the normalized operator
(*Metaplectic forms*, 1984, §II.1, p. 112). On the dominant chamber, the
normalization identity in `IsKPNormalizedIntertwiningFamily` encodes this
factorization with the denominators cleared.
The comparison takes an admissible inducing character \(\omega\) of real
exponent \(\lambda\), an induced section \(f\), and a flat family \(F\) through
\(f\). For each ordered root \(i\ne j\), it takes a root-power Hecke
character \(\chi_{ij}\) and a completed L-function \(\Lambda_{ij}\) for
that character, with \(\chi_{ji}=\chi_{ij}^{-1}\).
`IsKPNormalizedIntertwiningFamily.eq_factor_mul_integral` takes the completed
function for the opposite root as the dual completed function. The Lean proof
uses the ordered-root regularity condition to divide by the denominator.

The covariance results are consequences of this identity, holomorphy on the
strip, and the laws of the convergent integral. The ordered-root regular locus
is open and dense, so it meets the open dominant chamber. The Lean proof uses
the identity theorem in several complex variables to propagate scalar
equalities from a neighborhood of such a point across the convex strip.

For finite level, the flat twists of the input share its right invariance
under sufficiently small elements with trivial archimedean projection. Right
translation passes through the integral. Continuing equality at the original
and right-translated points gives
`IsKPNormalizedIntertwiningFamily.eventually_right_invariant_flatValue`, with
one neighborhood for the entire strip. The finite-level twisting lemma gives
the same property after dividing out the Weyl-transformed Iwasawa height.

On the strip for \(\lambda\), the untwisted value is
`flatBorelFamily P (N w (F ν)) (-fun i => ν (w⁻¹ i))`. Each evaluation is
holomorphic because the height factor is entire in the parameter.
For `IsKPNormalizedIntertwiningFamily.covariance_untwist`, the additive Haar
measure on the adeles gives \(K\) covolume one, and the target character is
obtained by conjugating \(\omega\) by the rational lift \(\sigma(P_w)\) of the
permutation matrix. The Lean proof applies
`isBorelInducedLaw_kpNormalizedIntertwining` to the height-untwisted integral,
multiplies by the completed root factor, and propagates the equalities for
the inducing subgroup, lifted unipotents and rational torus throughout the
strip.

Under these hypotheses, `IsKPNormalizedIntertwiningFamily.flatValueCovariance`
proves `KPNormalizedFlatValueCovariance`, which collects finite level, the
conjugate Borel-induction law and rational-torus invariance. With these
properties, the untwisted value belongs to `kpEisensteinSections` for the
conjugate character if and only if it is archimedean-smooth. The reverse
implication uses the fact that archimedean smoothness and finite level imply
continuity when the cover projection is a local homeomorphism.
