# Infinitesimal averaging and smoothness

This adapts `SmoothNorm` and `NeutralNorm` to an action on an affine smooth
commutative group \(K\). Here `TameInertia.HasAveraging` asks for an
`Averaging` structure (module `TameInertiaAverage`) on the kernel of
reduction of points for each square-zero affine test in `NormLifting`. This
hypothesis is used only on these infinitesimal groups of points.

The fixed group is locally of finite presentation as the kernel of the
coboundary. A fixed point on the reduction lifts to \(K\) by smoothness,
and `Averaging.fixed` corrects the lift to a fixed point. The fixed group
therefore satisfies the lifting criterion for smoothness.

For a map of groups with smooth source and affine target locally of finite
type, `smooth_of_kernel` reduces the lifting problem to surjectivity on
infinitesimal kernels. Indeed, lift to the source first and multiply the
lift by a preimage of the discrepancy in the target. For the norm this
surjectivity follows from `Averaging.norm` by composing with the fixed
inclusion. The kernel of the norm is then smooth by base change. The
differences map to this kernel is smooth by `Averaging.differences`,
using `relations_points` to compute its value on a tuple of points.

When \(K\) has geometrically connected fibres, the two maps factor through
the relative identity components of their targets. The smoothness and
quotient properties of these factorizations follow from `NeutralModel`,
giving `TameInertia.neutralNorm`. The full fixed group smoothness result
is available separately as `TameInertia.fixedGroup_smooth`.
