# Dimension of a smooth affine group by translation

`Lie.topologicalKrullDim_eq_finrank_kernel` compares the topological Krull
dimension of a smooth affine group over an algebraically closed field with
its tangent dimension at the identity. This supplies the geometric part of
the dimension calculation for a change of integral model and allows a
disconnected group.

The identity stalk gives the lower bound by `Lie.finrank_kernel_cast_le_topologicalKrullDim`.
For the upper bound, the affine scheme is quasi-compact, so it suffices to
bound stalk dimensions at closed points. Every such point is rational by
local finite type over the algebraically closed field. Left translation by
it is an isomorphism taking the identity to that point, and the equality of
stalk dimensions for flat locally quasi-finite maps applies to this
isomorphism. The dimension at the identity agrees with the dimension of the
Lie algebra by `Lie.finrank_kernel_cast_eq_ringKrullDim`.
