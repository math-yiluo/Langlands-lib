# Smooth separated group spaces over an algebraically closed field

`AlgClosedFieldGroupSpaceSchemeStatement` asserts scheme representability
of a separated algebraic space over an algebraically closed field with an
actual presheaf of groups and a smooth quasi-compact atlas. The representing
scheme has smooth, separated, quasi-compact structure morphism.

The proof takes an affine smooth atlas, which is nonempty because the
group has an identity section. A component's generic point has a field
as its stalk since the atlas is reduced. The schematic-neighbourhood
theorem gives a scheme open containing the image of an atlas neighbourhood
of this point. That neighbourhood contains a rational point. Every closed
point of the atlas is rational, and translating by its image times the
inverse of the chosen image gives a scheme chart at that closed point.
The closed-point chart criterion and open gluing give the representing
scheme. The atlas becomes a surjective étale morphism to it. Smooth
source descent gives smoothness, the closed diagonal gives separatedness,
and surjectivity from a quasi-compact scheme gives quasi-compactness over
the affine base.

The translation argument is the finite-type algebraically closed case of
Lemma 79.10.1 of the Stacks Project. The retained source
`stacks-group-algebraic-spaces-fields-2026-11-01`
(SHA-256 `8d652c67cd0a05469ce5a92e9dd8eb8428b4911b43e6d6d6c8e2541f3361734f`)
includes the proof in `0B8D.html`.
[Stacks Project, Lemma 79.10.1 (0B8E)](https://stacks.math.columbia.edu/tag/0B8E)
