# Regularization of the selecting test in completion coordinates

The model \(E/F\) is a finite cyclic extension of nonarchimedean local
fields with \(F\) of characteristic zero and \(E\) carrying the
finite-extension topology. The supplied topological group isomorphisms
respect restriction, regularity and orbital matching between the model
and the completion coordinates.
For a transfer-compatible upper test in the field model and
a regular lower matrix in completion coordinates,
`cyclicInductionDistinguishedRegularTransfer` gives a regularly
supported matching pair in completion coordinates. Each point where
the lower test is nonzero is regular semisimple. Each point where the
upper test is nonzero has regular semisimple restriction.
The new upper test is supported in the pullback of the
original nonzero set. It keeps the original pullback values
whenever the restriction is conjugate to the given lower matrix.

Push the Haar measures forward and apply
`cyclicInductionRegularCutoffMatching` to the image of the
lower representative. Pull back both tests. The assumptions
on the isomorphisms transport regular support and matching.
Lower conjugacy is preserved by the lower isomorphism, so
the restriction coefficients agree on the specified class.

The cutoff and coordinate pullbacks use Henniart–Herb, *Automorphic
induction for GL(n) (over local non-archimedean fields)*, Duke Math. J.
78 (1995), Theorem 3.8(ii), p. 142.
