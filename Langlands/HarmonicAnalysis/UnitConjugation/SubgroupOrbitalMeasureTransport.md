# Quotient measure transport to an open subgroup orbit

Let `p : G → D` be a continuous open homomorphism with normal image `Γ`, and
let `T` be a closed subgroup of `D`. The map on left cosets from
`p⁻¹(T) \ G` to `T \ D` is an open embedding. Its image is the orbit of the
identity coset under `Γ`. The coset map intertwines right translation by `g`
with right translation by `p(g)`.

The restriction of a full-support regular right-invariant measure on `T \ D`
to this open orbit pulls back to a nonzero regular measure on `p⁻¹(T) \ G`.
Right translation by `Γ` preserves the orbit and its restricted measure.
Equivariance of the coset map gives right invariance of the pullback.
Uniqueness up to positive scalar on the actual left quotient then compares
this pullback with any regular nonzero right-invariant measure upstairs.

This comparison derives from `subgroupOrbitCell` and
`exists_pos_smul_eq_of_rightInvariant_quotient`. In semisimple descent it
identifies an integral over the quotient of a lifted stabilizer with the
integral over the corresponding subgroup orbit on the Lie algebra side.
