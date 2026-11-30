# Fixed-profile cuspidal finiteness on the canonical adelic quotient

The proof takes the intersection of the original cuspidal form submodule
with the prescribed finite-level submodule, the kernels of the central
operators from \(J\), and the inverse images of \(E\) under the linear
compact profile maps. The scalar and form versions of finite-level
invariance agree by evaluation. The centre action commutes with restriction
to the infinite slices, and the slices together determine the form.
The product coordinates on the adelic group identify the slice profiles
with the scalar profiles. Pointwise normalized period vanishing gives the
geometric proper-parabolic periods required by `fixedProfileCuspidalFiniteness`.
That theorem makes the intersection finite dimensional.

The represented cuspidal classes on \([G]\) form a submodule. Add the
representatives for the sum of two classes and scale a representative
for a scalar multiple. The original form submodule, left \(A_G\)-invariance
and the equalities almost everywhere are all preserved. Its representatives
belong to the image of the finite-dimensional form submodule under
`finitePlotSmoothEvaluation`. The theorem `exists_finiteDimensional_of_ae_eq`
bounds the classes in the image of the square-integrable part of that
function space under passage to classes. It uses the existing measure
`canonicalMeasure` and evaluation at the chosen coset representatives.

In the reverse direction of the membership equivalence, a scalar automorphic
representative determines a form via `ofRationalSmoothFunction`.
`groupSchemeCanonicalFullAEL2ContinuousCuspidality` turns the cuspidality
of its class into vanishing of all pointwise normalized periods. The level,
central ideal and profile conditions put the form in the stated intersection.
This implements the fixed-type finiteness bound in the number-field proof of
Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 9.7.3 after (9.43), printed pp. 266–267 (PDF pp. 278–279). Theorem
6.3.4, printed pp. 164–165 (PDF pp. 178–179), is the admissibility input
in that argument. The Lean proof uses the fixed-profile cuspidal finiteness
theorem on the original form carrier. The literature identifier is
`getz-hahn-2024-automorphic-representations`, with SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
