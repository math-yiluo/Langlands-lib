# Finite-place exceptional images

The local factors of the exceptional representation in Kazhdan and Patterson,
*Metaplectic forms*, Theorem II.2.1 (p. 118), are images of the standard
longest-element intertwining integrals. In positive matrix size Theorem I.2.9(a)
(p. 72) identifies each image with the irreducible socle of the target principal
series.

`KPFinitePlaceImageType` says that the image is admissible and irreducible and
that each of its equivariant endomorphisms is a unique scalar multiple of the
identity. `kpFinitePlaceImageType_of_pos` proves these properties for a realization
of a finite-place exceptional component in positive matrix size.

The admissibility proof embeds the image into the admissible target principal
series and pulls the action back through the finite-place topological group
equivalence. The irreducibility proof uses the diagonal cocycle comparison and
`kpExceptionalLocalComponent` to make the inducing central character exceptional.
It applies `kpExceptionalImage` to the given integral and transports its
irreducible action through the same group equivalence. The admissible form of
Schur's lemma supplies the scalar and its uniqueness.
