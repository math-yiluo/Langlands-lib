# Morphisms to an analytic space form an étale sheaf

`Langlands.Analytic.SaturatedAtlasPresentation.etaleHomSheaf` proves
`EtaleHomSheafStatement.{u, v}`. Over any complete ultrametric normed field
`K : Type u`, including one with the trivial norm, the presheaf
`U ↦ Hom(U.left, T)` on the small étale site of `X` is a sheaf for
`etaleTopology X`. The localized analytic spaces `X` and `T` lie in
`LocalizedCategory.{u, v, v} (K := K)` for an independent universe `v`.

The proof applies `etaleHomSheaf_of_finiteEtaleAffinoidHomDescent` with
`finiteEtaleAffinoidHomDescent`. The latter descends a compatible morphism to
an arbitrary localized target along a finite étale surjection of small
affinoid spectra. The reduction uses finite étale pieces of a jointly
surjective family to obtain maps on a covering of the base by affinoid
charts. Étale pullback and uniqueness of descent give agreement of the maps
on overlaps, and `exists_hom_of_chartCover` glues them. Joint surjectivity
of pullbacks of the generating covering sieves then gives existence
of amalgamations on the small étale site, with uniqueness supplied by
`etaleCoverHomExt`.

This is the finite-map reduction of Berkovich, *Étale cohomology for
non-Archimedean analytic spaces* (1993), Lemma 4.1.1 and Proposition 4.1.3
(printed pp. 82–84). For the arbitrary-target case, the finite étale image
step corresponds to Berkovich's Remark 4.1.5 and Conrad–Temkin,
*Non-archimedean analytification of algebraic spaces* (2009), Theorem 4.1.2.
The `FiniteEtaleAffinoidHomDescent` module implements that step using images
of rational domains.
