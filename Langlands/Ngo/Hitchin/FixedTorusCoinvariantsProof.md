# The norm and the fixed torus

`fixedTorusCoinvariants` proves `FixedTorusCoinvariantsStatement`.

The norm \(\sum_{g \in G}\rho(g)\) on the lattice \(N\) descends to a
linear map \(N_G\to N\). Multiplication by the cardinality of the finite
group \(N_G\) kills the image. The specified basis makes \(N\) free over
\(\mathbb Z\), so the image vanishes.

In `PowerCoordinates.matrixAction_sum_zero` project the sum of the
endomorphisms of the split torus onto each coordinate. The coefficient
of the \(i\)-th projection in coordinate \(j\) is the \(j\)-th entry of
the lattice norm of the \(i\)-th basis element. Every coefficient thus
vanishes. By `fixedNorm_inclusion` the fixed norm followed by the
inclusion is zero, so the kernel universal property makes the fixed norm
zero. Composing in the other order and using `inclusion_fixedNorm` gives
\(|G|\) times the identity on the fixed subgroup. This proves the
torsion assertion without any condition on the characteristic.

For the geometric assertion write \(i:H\to T\) for the fixed subgroup
inclusion and \(n=|G|\). When \(n\) is invertible, multiplication by \(n\)
on the smooth ambient torus \(T\) is étale. Its composite with the
immersion \(i\) is formally unramified and equals the composite
\(H\to\operatorname{Spec} k\to T\) through the unit. Cancellation gives
formal unramifiedness of the structure map of \(H\). This map is locally
of finite type by immersion in \(T\), hence locally quasi-finite. It is
also affine by the kernel description, hence quasi-compact. Over a field
these properties give finiteness by `IsFinite.of_locallyQuasiFinite`.
