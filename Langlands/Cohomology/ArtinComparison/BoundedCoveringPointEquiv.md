# The global point correspondence for a bounded covering algebra

The equivalence `boundedCoveringPointEquiv` assembles the affine fibre
bijections of `BoundedCoveringFibrePoints` into a bijection from the
covering space to the complex points of the algebraization. The theorem
`boundedCoveringPointEquiv_over` shows that this bijection commutes with
projection to the complex points of the base.

The construction chooses an affine neighbourhood of each base point.
To prove the formula `boundedCoveringPointEquiv_apply_affine` on any such
neighbourhood, the proof compares both choices with an affine open
contained in their intersection. On nested affine opens the points agree
because they give the same evaluations on the section ring of the larger
preimage open. The formula for affine fibre evaluations reduces this
agreement to compatibility of the comparison maps with restriction.
