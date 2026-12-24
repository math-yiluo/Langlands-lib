# The centralizer of the pinned matrix torus

`Langlands.Endoscopy.Cover.PinnedDualGroup.centralizer` proves
`PinnedDualGroup.CentralizerStatement`. A matrix in the dual fibre that
commutes with every value of the pinned torus embedding \(j\) belongs to
the image of \(j\).

First, `torusPoint_surjective` shows that the parametrization by dual
points exhausts the complex points of the pinned torus \(\widehat T\).
Write \(e:X^*(\widehat T)\simeq Y\) for the weight equivalence of the
root data. For \(s\in\widehat T(\mathbb C)\), define
\[
  t_s(y)=(e^{-1}y)(s).
\]
Evaluation turns addition of rational characters into multiplication of
units. Thus \(t_s\) is a dual point, and `characterValues_torusPoint`
gives \(\chi(\operatorname{torusPoint}(t_s))=\chi(s)\) for every
character \(\chi\). Characters separate points of a split torus.

Next, `dual_eq` writes the given matrix as the image of a complex point
\(x\) of the pinned group. Surjectivity just proved and injectivity of
the matrix representation imply that \(x\) commutes with every point
in the image of \(\widehat T(\mathbb C)\). Since \(\mathbb C\) is infinite
and the torus is split, `normalizerPointsInfiniteField` identifies this
pointwise centralizer with the rational points of the torus centralizer.
The theorem `maximalTorusCentralizer` identifies the latter subgroup
functor with the image of the maximal torus in a connected reductive
group. This places \(x\) in the image of a torus point \(s\). Using
\(t_s\) once more expresses the original matrix as \(j(t_s)\).
