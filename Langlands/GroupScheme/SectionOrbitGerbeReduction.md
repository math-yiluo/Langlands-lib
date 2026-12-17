# Identifying the orbit fibre

`sectionOrbitGerbe` proves `SectionOrbitGerbeStatement` by applying
`sectionOrbitGerbe_of_twist` to `FppfTorsor.twistedTorsorStatement`.

`sectionOrbitGerbe_of_orbitGerbe` proves `SectionOrbitGerbeStatement`
from `OrbitGerbeStatement`. The theorem `sectionOrbitGerbe_of_twist`
combines this with the construction from contracted products in
`OrbitGerbeReduction`. The application is the neutralization in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §2.2, Proposition 2.2.1.

The adjunction between composing a structure map and pulling back
translates points and equivariance to the original base. Cancelling
the open immersion reduces the stabilizer of the chosen point to that
of \(\epsilon(c)\). Use `mem_range_fibreInclusion_iff` and the
comparison for successive pullbacks to identify it with the pullback
of the group over the section.

For `hasLocalFrame_iff_overParameter`, a quotient object over \(c\)
has a local frame by `exists_sectionFrame`. Conversely, over a cover
with a frame, pull back to the product of the cover with the torsor.
The tautological torsor point there differs from the given frame by a
translation. Invariance of \(\chi\) and the section identity give the
desired parameter equation on this product. The projection onto the
torsor is an effective epimorphism, so the equation holds on the torsor.

The orbit in \(Z\) is smooth by composition with the open immersion.
`smooth_sectionStabilizer` gives smoothness of the section group, and
its closed immersion into the pulled-back affine group gives affineness.
After base change the general orbit theorem therefore applies. The
parameter criterion identifies its essential image.
