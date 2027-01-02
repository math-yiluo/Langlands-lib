# Smooth compact pullbacks over regular support

`KPArchRegularKernel g` means that every point of the closed support of
$g$ has regular semisimple matrix coordinates at all infinite places.
`KPTraceCoverData.exists_sectionKernelPair_of_regular` proves that each
pure kernel with this property admits a matching ordinary section kernel
in rank $r+1$ for $r>0$, under `KPMezoAssumptionOne`.

The main step is `KPArchRegularKernel.exists_pullback` for totally complex
fields. It realizes the function `kpComplexSectionPullback n g` as a
smooth compact kernel for every positive degree $n$. The argument extends
the regular-support method of `KPArchRegularSmoothProof` to the product of
ordinary complex matrix groups in arbitrary rank above one.

* `kpComplexAdjointCoeff` takes the coefficient of degree $m$ in the
  characteristic polynomial of $Z\mapsto XZY-Z$ on $m$ by $m$ complex
  matrices. Substituting $(X,Y)=(x,x^{-1})$ gives `weylDiscriminant x`.
  As in `continuous_weylDiscriminant`, choose the matrix standard basis
  and use the universal characteristic polynomial. The coordinates of the
  endomorphism are smooth by matrix multiplication and linear evaluation.
  Induction on the universal coefficient polynomial then proves smoothness
  in the pair of matrix arguments. Substitution is smooth on the group.
* Regularity of $x^n$ implies regularity of $x$. Both discriminants are
  nonzero by `det_ordinaryWeylDifferential`. Their complex moduli and the
  quotient `kpComplexWeylRatio` are therefore smooth at $x$.
* In mixed coordinates, the complex matrix at each place is the smooth
  projection `complexPlaceGLProjection`. At points whose powers belong to
  the support of $g$, regularity passes to this projection by base change
  of the characteristic polynomial. Multiply the smooth local ratios and
  the smooth power composite. Off the preimage of the support the pullback
  vanishes on a neighbourhood. Finally `kpArchRegularPower` gives the
  compactness needed to realize this function as a test.

For $n>2$, the primitive root hypothesis forces the number field to be
totally complex. Apply `complex_sectionKernelPair` to the test just
constructed. The coprimality condition at two excludes $n=2$. For $n=1$,
`degreeOne_sectionKernelPair` works over every number field and does not
require regular support.
