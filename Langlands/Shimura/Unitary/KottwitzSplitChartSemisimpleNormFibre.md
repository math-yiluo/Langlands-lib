# Uniqueness of the twisted class in a semisimple norm fibre at a split chart

`splitChartSemisimpleNormFibre` proves
`Langlands.Shimura.KottwitzLocal.SplitChartSemisimpleNormFibreStatement`.
It gives a Frobenius-twisted conjugator between any two extension points
whose ordered norms are geometrically conjugate to the same semisimple
base point. The proof of `normFibreIsTwistedClassAt_of_split_geometricNorms`
works for every base point of a split chart.

Let \(L\) be the unramified field of the test datum and let \(K_s\) be the
completion at an upper place \(s\) of \(K\). The ordered norm in the chart
component over \(T=K_s\otimes_{\mathbb Q_p}L\) is the cyclic norm for
Frobenius on the \(L\)-factor, by `map_norm_of_twist` and `upperFactor_twist`.
The first part of `cyclicNormLemma` associates each of the two norms to an
element of \(\mathrm{GL}_n(K_s)\). If \(n=0\), the general linear factor is
trivial and its twisted conjugator is the identity.

For \(n>0\), choose a complex embedding indexing \(s\) in the geometric
chart. The map \(T\to\overline{\mathbb Q}_p\) from `placeTensorEmbedding`
intertwines the upper factor with the corresponding geometric factor
and restricts to the place embedding on \(K_s\). Mapping the association
and geometric norm conjugacies gives conjugacy of the two associated
matrices to the same geometric matrix of the base point.
Writing the resulting conjugacy between these matrices as an
intertwining equation lets `exists_units_intertwiner_of_map` descend its
invertible solution to \(K_s\), which is infinite. Base change and the
association conjugacies then give conjugacy of the two norms over the
cyclic algebra \(T\). The last part of `cyclicNormLemma` yields the twisted
conjugator in this upper factor.

The two multiplier norms coincide because the geometric group
conjugacies preserve the multiplier and the embedding of \(L\) is
injective. The same norm lemma in dimension one gives the twisted
conjugator in \(\mathrm{GL}_1(L)\). The inverse of
`extensionCoordinatesMulEquiv` combines these conjugators into an
extension point. `extensionCoordinates_twist` verifies its twist in each
coordinate.

The cyclic norm lemma used here is Henniart and Lemaire,
*Changement de base et induction automorphe pour \(\mathrm{GL}_n\) en
caractéristique non nulle* (2011), §I.2.2, printed p. 12, PDF p. 20.
It extends the cyclic field case of Arthur and Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §1, Lemma 1.1, printed pp. 3–4, PDF pp. 17–18.
The determinant specialization argument used to descend conjugacy is
described in `MatrixConjugacyDescent`.
