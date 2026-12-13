# Continuation and the two functional equations

The compact-finite version of Kazhdan and Patterson, *Metaplectic forms* (1984),
Theorem II.1.3, p. 111, considered here is
`Langlands.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement`.
It concerns the Eisenstein series and normalized intertwining operators on sections
whose right translates by the archimedean compact subgroup span a finite-dimensional
space.

Fix the cover, splitting, character of the kernel and covolume-one measure.
From `kpCoverKFiniteSections` take the two continuation assertions and the
Eisenstein functional equation. For each character and exponent, keep the Eisenstein
family and its domain unchanged. For each section use the continuation property and
scalar meromorphy at every evaluation point. These are the first two conclusions for
that section. The additional Fréchet meromorphy and the assertions about singularities
are unnecessary for this step.

The composition law in `kpCoverKFiniteIntertwiningCocycle` uses a
submodule of compact-finite vectors. Rewrite membership in this submodule with
`mem_kpArchimedeanFiniteEisensteinSections`. This identifies both the source
and conjugate section spaces with the sets used for continuation.

Supply these inputs and the composition law to
`kpEisensteinContinuationKFiniteProperties_of_continuations`. This lemma extends
the chamber identities to the entire specified chamber and intersects the regular
domains for the Eisenstein series and the finitely many permutations. The resulting
domain for each character works for every compact-finite section. At a regular
parameter the first intertwiner takes its value in the compact-finite section space
for the conjugate character. Hence whenever the permuted parameter is regular for
that character, the same value can be used in both the Eisenstein functional
equation and the composition law for every second permutation.
