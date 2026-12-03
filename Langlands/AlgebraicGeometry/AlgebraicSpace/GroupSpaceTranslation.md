# Left translation in a presheaf of groups

`GroupSpaceTranslation.leftTranslateIso` acts on the underlying presheaf of
a presheaf of groups using a point over the base. At each test scheme it
multiplies on the left by the pullback of that point. The group homomorphisms
of the presheaf make the operation natural. The inverse translates by the
inverse base point. An isomorphism identifying the underlying presheaf with
another presheaf transports the translation to the latter.

If `p` and `q` are two global points, translation by \(qp^{-1}\)
carries the restriction of `p` to the restriction of `q` on each test.
`exists_translated_chart` applies this identity to an open chart and two
actual global atlas points. `exists_atlas_point_above` uses the group
identity on a test scheme and tests the surjectivity of the atlas on it.

These are the pointwise operations that give translated scheme charts
in the proof of Lemma 79.10.1. The source
`stacks-group-algebraic-spaces-fields-2026-11-01`
(SHA-256 `8d652c67cd0a05469ce5a92e9dd8eb8428b4911b43e6d6d6c8e2541f3361734f`)
contains the proof in `0B8D.html`.
[Stacks Project, Lemma 79.10.1 (0B8E)](https://stacks.math.columbia.edu/tag/0B8E)
