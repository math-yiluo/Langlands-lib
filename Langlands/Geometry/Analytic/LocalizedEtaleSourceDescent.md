# Source descent of étaleness in the localized analytic category

`Langlands.Analytic.SaturatedAtlasPresentation.localizedEtaleSourceDescent`
proves `LocalizedEtaleSourceDescentStatement.{u, v, w}`. A localized
arrow `F : X ⟶ Y` is étale if `q i ≫ F` is étale for each arrow of a
jointly surjective étale family `q i : U i ⟶ X`. The complete ultrametric
normed field may carry the trivial norm. The field, space and cover-index
universes are independent.

The proof applies `localizedEtaleSourceDescent_of_etaleHomSheaf` to
`etaleHomSheaf`. The reduction passes to numerators of right fractions.
Around a point in the source of the cover arrow, it finds a common open
restriction on which the cover and its composite are finite étale.
For each target chart there, the exact composite chart preimage maps
surjectively and étale onto the intermediate domain. The affinoid
quotient and the étale Hom sheaf property identify this domain with an
affinoid spectrum. Recognition and descent of the coefficient maps
then give finite étaleness of the original map near the image point.
Joint surjectivity covers the source of its numerator.

The local finite étale geometry is that of Berkovich, *Étale cohomology
for non-Archimedean analytic spaces* (1993), §3.3. The affinoid descent
step corresponds to Conrad and Temkin, *Non-archimedean analytification
of algebraic spaces* (2009), Lemma 3.2.1 and the discussion following it.
