# Volume tests in one entry of a complete linear flag

`IsSignedEntryBasis` describes the field coordinates of the exponential
basis on a ray. They are distinct, nonzero and signed in real and
imaginary coordinates, and their embedded upper unipotents give the
whole set of exponential basis elements. `entry_basis` produces such a
family indexed by the real dimension of the field.

Consider a frame in the unweighted real and imaginary matrix coordinates
`MatrixFrame.read 1`, and distinct indices $i,j$. The tests concern the
**negative** of the ray for $(i,j)$, so the upper parameter in the
embedded two-coordinate group occupies $(j,i)$. For a singleton block
of scale $c$, with scale $r$ on each real entry coordinate, the tests
for the correction $d$ reduce to

* $c=dr$ over the reals (`real_entry_volume`),
* $2c=dr^2$ over the complex numbers (`complex_entry_volume`).

The equivalences hold also for zero $r$. They only determine a unique
correction when $r$ is nonzero.

`entry_basis` uses `entry_raySpace` and the disjointness of distinct
weight spaces to identify exactly the basis vectors in the ray. Reindexing
by the real field dimension, it reads their common matrix position and
exponentiates the single-entry matrices. The real and imaginary parts
inherit `SignedEntries` from the frame. In dimension one the single nonzero
entry has absolute value one. In dimension two whichever coordinate is
nonzero on the first vector must vanish on the second, and the second has
a nonzero remaining coordinate. Both nonzero readings have magnitude one,
so the unsigned area is one. `embed_unitary` gives compactness of the Weyl
element, allowing `RootBases.VectorVolume.real_iff` and `complex_iff` to
compute the tests. The factor two comes from the complex trace convention.

This is an internal matrix calculation for the measures in the normalized
intertwiner of AGIKMS v3 §1.7 pp. 24–25 and Theorem 1.8.1 p. 27. It
specializes the two opposite root images in `ArchimedeanEntryRays` and
the vector tests in `ArchimedeanVectorVolume`.
