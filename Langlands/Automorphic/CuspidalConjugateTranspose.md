# Conjugate inverse transpose on a cuspidal realization

`infiniteConjugateTranspose` is the group equivalence on the archimedean
general linear group obtained by applying `g ↦ ᵗg⁻¹` and then applying CM
conjugation entrywise. `finiteConjugateTranspose` makes the same construction
on the finite adelic group. `compactConjugateTranspose` and
`envelopingConjugateTranspose` use the corresponding compact and
infinitesimal operators. `envelopingConjugateTranspose_generator` identifies
the image of each real Lie generator.

`exists_conjugateTransposeEquiv` supplies a linear automorphism of a
conjugate self-dual cuspidal realization over a totally complex CM field.
It intertwines the original finite, compact and enveloping actions with
their specified conjugate inverse-transpose actions.

The proof uses `fullTransposePairing` to compare the cuspidal
inverse-transpose image with the contragredient of the original realization.
At infinity all places are complex, so `complexTransposePairing` supplies
each of the local forms. Conjugate self-duality identifies the CM image
with the same contragredient. Uniqueness of the contragredient gives an
equivalence between the inverse-transpose image and the CM image.
The actual pullback equivalences on the original carrier convert this to
the three intertwining equations.

The two transformations are those used by Clozel (1991), §3.1,
Corollary 3.4, printed p. 108. Source `clozel-1991-selfdual-galois`,
SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
[Clozel (1991), Corollary 3.4](https://www.numdam.org/item/PMIHES_1991__73__97_0/)
