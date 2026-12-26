# Theta factors of a face in its own space

The module `Langlands.Endoscopy.Weighted.PrimeFaceTheta` describes the simple roots of
`Q ∩ M_{Q'}` in `𝔞_Q`, for faces `Q' ⊆ Q ⊆ P` of a chamber `P`. They are the projections to
`𝔞_Q` of the simple roots of `P` that vanish on `𝔞_{Q'}` but not on `𝔞_Q`.

The first five results reproduce private lemmas of `Langlands.LinearAlgebra.GMFamiliesFaceTheta`
with the same proofs: `face_mem_leviSimple_iff`, `face_orthogonal_face_inter`,
`face_restrictedRoot_simple_eq_zero_iff`, `face_projectedSimple_independent` and
`face_mem_projected_leviSimple_iff`. That module uses them only for the factor `θ̂`.

New results:
- `theta_face_leviRoots` expresses
  `theta (faceSpace R a Q) (Q ∩ leviRoots R Q')` as `thetaOf` of these projected simple roots.
- `faceIndices_empty`: every simple root vanishes on the space of the face `∅` (the group `G`).
