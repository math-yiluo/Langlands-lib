# Induction on relative dimension for Artin's local effacement

`ArtinConstantLocalEffacementStatement` (in `ConstantEffacement`) asserts,
for every smooth affine complex scheme \(Y\), every \(R\)-module \(M\) with
finite underlying set, every \(q\) and every complex point \(y\), that classes
in \(H^{q+1}(Y(\mathbf C), M)\) with constant coefficients are killed on some
étale object of \(Y\) with a complex point over \(y\). It is the case of
constant coefficients of SGA 4, Exposé XI, Lemme 4.5
(`sga4-1973-tome3-deligne-xvii-original-scan`, printed pp. 75–77, PDF
pp. 78–80). This module reduces it to three geometric statements, which
are not proved here.

- `ArtinElementaryFibrationNeighborhoodStatement` (in `ElementaryFibration`):
  pointed affine neighbourhoods carry elementary fibrations over smooth
  affine bases of one dimension less (SGA 4, XI Définition 3.1 and
  Proposition 3.3, printed pp. 68–72, PDF pp. 71–75).
- `ArtinElementaryFibrationRowsStatement`: let \(S\) be a smooth affine
  complex scheme, \(f : X \to S\) a morphism of complex schemes locally of
  finite type with `HasRelativeCurveCompactification f`, and \(M\) an
  \(R\)-module with finite underlying set. Write \(C\) for the constant
  sheaf \(M\) on \(X(\mathbf C)\), \(D\) for the ordinary direct image along
  \(f(\mathbf C)\) and \(K\) for `ordinaryDirectImageResolution S X f R C`, so
  that \(H^q(K) = R^qD(C)\). The statement asserts that \(R^{i+2}D(C) = 0\)
  for all \(i\), and that \(H^0(K)\) and \(H^1(K)\) satisfy
  `HasAffineEtaleLocalTrivializations`: every pointed étale neighbourhood of
  a complex point of \(S\) is refined by a pointed affine étale object over
  whose complex points the sheaf is the constant sheaf of a finite module.
  In the proof of SGA 4 XI 4.5 (printed p. 76, PDF p. 79) the
  corresponding facts for the constant sheaf \(\mathbf Z/n\) are obtained by
  computing directly the higher direct images along the open immersion
  \(j : X \to \bar X\) into the compactification, and then applying the
  Leray spectral sequence for \(f = \bar f \circ j\), which lets one compute
  the direct images along \(f\) fibre by fibre: \(R^0 f_* \mathbf Z/n =
  \mathbf Z/n\), \(R^1 f_* \mathbf Z/n\) is locally constant with finite
  fibres, and \(R^q f_* \mathbf Z/n = 0\) for \(q > 1\). The statement here
  is the analogue for the constant sheaf of an arbitrary finite module \(M\),
  with the two surviving rows recorded through pointed affine étale
  trivializations, which is the form the induction uses. A locally constant
  sheaf with finite fibres on \(S(\mathbf C)\) becomes constant on étale
  neighbourhoods by Théorème 4.4(i) (printed p. 74, PDF p. 77), which rests
  on Riemann's existence theorem 4.3; affine pointed refinements of those
  neighbourhoods then give the trivializations. The rows can also be
  derived from the local topological triviality of
  \(X(\mathbf C) \to S(\mathbf C)\), noted in Variante 4.6 (printed p. 77,
  PDF p. 80): its fibres are connected smooth curves that are not complete,
  that is, compact Riemann surfaces minus a nonempty finite set, whose
  cohomology with finite constant coefficients is finite in degrees zero
  and one and vanishes above degree one.
- `ArtinConstantLocalEffacementDegreeOneStatement`: the case \(q = 0\) of
  `ArtinConstantLocalEffacementStatement`, that is, classes in
  \(H^1(Y(\mathbf C), M)\) on smooth affine \(Y\). In SGA 4 XI 4.5 (printed
  p. 77, PDF p. 80) the case of degree one is separate: \(H^1\) of
  \(Y(\mathbf C)\) and of the étale site with coefficients \(\mathbf Z/n\)
  both classify principal coverings with group \(\mathbf Z/n\), so by
  4.3(iii) every classical class comes from a principal étale covering, on
  which it vanishes.

`artinConstantLocalEffacement_of_elementaryFibrations` proves
`ArtinConstantLocalEffacementStatement` from these three statements. The
proof first replaces \(Y\) by an affine open neighbourhood smooth of some
fixed relative dimension \(n\)
(`exists_affineOpen_smoothOfRelativeDimension`); effacement on an open
subscheme containing the point gives effacement on \(Y\). It then argues by
induction on \(n\).

- For \(n = 0\), `constantLocalEffacementAt_of_smoothOfRelativeDimension_zero`
  applies, because the complex points are discrete.
- For \(n + 1\), degree one is the third statement. For degree \(q + 2\), take
  an elementary fibration \(f : U \to S\) on a neighbourhood \(U\) of the
  point with \(S\) smooth affine of relative dimension \(n\). By the second
  statement, the higher direct images vanish and the two rows
  \(R^0D(C)\) and \(R^1D(C)\) are étale locally constant with finite stalks.
  `effacedAtComplexPoints_of_affine_trivializations` and the induction
  hypothesis on the affine étale objects of \(S\), which are smooth of
  relative dimension \(n\), efface the derived sections of the two rows
  in degrees \(q+2\) and \(q+1\).
  `effacedAtComplexPoints_pullbackSections_of_twoRows` then effaces
  \(H^{q+2}\) of the constant sheaf over the pulled-back étale objects, and
  `constantLocalEffacementAt_of_effacedBase` gives the pointed effacement
  on \(U\).
