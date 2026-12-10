# Field-point classes of a compatible Tate frame

For an admissible field spectrum with its identity geometric point, a
polarized representative and a Weil-compatible adelic Tate frame determine
a level datum at every original Harris level. `cmFieldFrameLevelData`
takes the right orbit of the same frame at each level. The point functor
at the identity has trivial automorphism group by
`fundamentalGroup_identity_eq_one`, so every such orbit is invariant.

When the representative satisfies the determinant and numerical conditions,
`cmFieldFrameClass` gives its pointed normalized class.
`cmFieldFrameClass_map` computes a level arrow by the right translate of the
frame via the regular-source similitude comparison. This specializes to
forgetting the fine orbit along an inclusion, as
`cmFieldFrameClass_inclusion` records. Conversely, `exists_cmFieldFrameClass`
takes a representative of a pointed class and a frame in its specified orbit.

These formulas follow from the fixed-orbit level functor and the definition
of the numerical class tower in `HarrisNumericalWeilTower`.
