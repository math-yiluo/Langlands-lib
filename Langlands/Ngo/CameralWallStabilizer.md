# Extending a stabilizer point in the ambient group

The comparison specifies a conjugate in the ambient group. To use this
formula for the regular centralizer, `lift_stabilizer` shows that extending
the ambient point suffices. For an injective algebra map \(A\to B\),
the stabilizer equation over \(A\) can be tested over \(B\). Indeed its
target is the affine Lie scheme. `cancel_affine` presents an affine target
as a spectrum and uses full faithfulness of the relative spectrum functor
to reduce the comparison to cancellation on coefficients.

By naturality of the action and of the section point, the equation over
\(B\) holds by `exists_jPoint_iff`. Hence the extended point comes from
the stabilizer over \(A\). Its restriction is the prescribed point by
naturality and injectivity of `jPoint`.
