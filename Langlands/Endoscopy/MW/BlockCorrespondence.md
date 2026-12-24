# Two restrictions on Levi correspondence in dimension three

`Langlands.Endoscopy.MW.BlockCorrespondenceStatement` gives a matrix
calculation for the untwisted identity endoscopic datum. It tests the
scope of the correspondence assertions in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3, p. 60,
using the definition of \(D\) in I.1.8, p. 12.

Over any field of characteristic zero let \(G=\mathrm{GL}_3\) and let
\(M=\mathrm{GL}_2\times\mathrm{GL}_1\) be the standard block subgroup.
`Block` is the vanishing of the four off-block entries. The theorem
exhibits this subgroup and proves that it is its own normalizer.
For the identity datum with trivial twist and unit parameter, matching
of semisimple elements in each group is conjugacy over the algebraic
closure. The matrix tests below hold over that closure as well as the
ground field since the field in the statement is arbitrary.

* The matrices \(\delta=\operatorname{diag}(1,2,3)\) and
  \(\gamma=\operatorname{diag}(1,3,2)\) have diagonal centralizers in
  \(G\) and are conjugate there. No conjugation of \(\gamma\) by the
  normalizer followed by conjugation by an element of \(M\) gives
  \(\delta\). In particular even allowing both conjugators over the
  algebraic closure does not suffice. Ambient matching of points in a
  Levi does not imply matching up to its normalizer in this generality.
* The centralizer of \(\varepsilon=\operatorname{diag}(1,2,2)\) in
  \(M\) is diagonal. Its centralizer in \(G\) contains two noncommuting
  elements. Thus the pair \((\varepsilon,\varepsilon)\) illustrates why
  the strong regularity condition defining \(D\) must be tested in the
  ambient group when passing to ambient pairs.

The formal statement is in terms of the matrices, their centralizers
and the conjugacy equations. The interpretation uses that the diagonal
group is a torus and that these matrices are semisimple. The second
example concerns strong regularity only. Passage from Levi conjugacy to
ambient conjugacy of semisimple points still holds.
