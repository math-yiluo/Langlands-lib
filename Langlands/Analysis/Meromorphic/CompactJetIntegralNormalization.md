# Holomorphic normalization of compact jet integrals

`HasCompactJetIntegralNormalization` gives a family of bounded linear
operators from compact test jets into a complex Banach space, holomorphic
in operator norm. The weighted jet integral is integrable on the convergence
set. Whenever a fixed jet has a holomorphic continuation of its integral
times the specified multiplier, the operator applied to that jet equals
the continuation throughout the domain.

`HasCompactJetIntegralContinuation.normalize` constructs this family when
the denominator of a cleared continuation is a nonzero constant times the
product of distinct linear factors with roots in a preconnected open domain.
The multiplier is holomorphic there, and the convergence set contains a
neighborhood of a point in the domain away from those roots.

The construction uses `exists_differentiableOn_prod_sub_smul_apply`.
Iterating the divided slope in the space of bounded linear operators
preserves holomorphy in operator norm. For an input that vanishes under the
numerator at every root, each slope divides the corresponding linear factor
and preserves vanishing at the remaining roots. For a jet with a normalized
continuation, the identity theorem equates the weighted numerator evaluated
on that jet with the product of linear factors times the continuation. This
gives the required vanishing. Canceling the factors near the convergence
point and applying the identity theorem again gives agreement everywhere.
