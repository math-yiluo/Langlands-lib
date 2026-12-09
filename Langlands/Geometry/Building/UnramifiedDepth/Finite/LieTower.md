# Coefficient towers for generic Lie algebras

The generic Lie base change map extends coefficients on the kernels of reduction
from dual-number points to field-valued points. To compare direct and iterated
extension along a field tower, project both tangent points to the original
group scheme. The projection formula for `towerBaseChangeIso` and the
composition of the dual-number coefficient maps give equal projections.
The pullback equivalence then gives equality of the tangent points, and
`GenericLie.equiv` transfers the equality to generic Lie elements.
Naturality in the group follows from `Lie.kernelFieldExtension_target`.
These identities give the differential maps used when comparing Lie lattices
over a common maximal unramified field.
