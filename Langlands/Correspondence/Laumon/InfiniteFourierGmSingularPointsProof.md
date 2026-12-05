# The singular points of \(\mathbb G_m\) at \(\infty'\)

This module proves `InfiniteFourierGmSingularPointsStatement` (theorem
`infiniteFourierGmSingularPoints`), stated in
`LocalFourierGlobalMonodromyInputs`. In the stationary phase of Laumon
1987, (2.3.3.1)(iii), printed p. 161, the generic monodromy at
\(\infty'\) of a Fourier transform is a sum over the points of
\(D - U\). In the proof (2.5.5), printed p. 168, the open is
\(U = \mathbb G_m\), so \(D - U = \{0, \infty\}\). The proposition is the
Lean form of this equality: the image of the closed pair \((0,\infty')\)
lies outside \(\mathbb G_m \times \bar s\), and every geometric point of
the special fibre \(D \times \bar s\) of the chart at \(\infty'\) that lies
over \(\bar s\) and outside \(\mathbb G_m \times \bar s\) is the image of
\((0,\infty')\) or of \((\infty,\infty')\). The module also shows that the
image of \((\infty,\infty')\) is such a point (`gmInfinitySingularPoint`).
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Mathematical argument

Write \(D = \mathbb P^1_k\) and \(\bar s = \operatorname{Spec}\bar k\) for
the geometric special point of the henselian trait at \(\infty'\). The
special fibre \(D \times \bar s\) is the base change of \(D\) along
\(\bar s \to \operatorname{Spec} k\). Let \(z\) be a geometric point of it
outside \(\mathbb G_m \times \bar s\). Its image \(w\) in \(D\) is not in
\(\mathbb G_m\), so \(w\) is the origin \(0\) of the affine chart
\(A\) or the point \(\infty\) outside that chart. Both points are
\(k\)-rational. Over a \(k\)-rational point \(w\) given by a section
\(s\colon \operatorname{Spec} k \to D\), the fibre of
\(D \times \bar s \to D\) is the base change of \(s\), that is, a copy of
\(\bar s\). This has one point. So \(z\) is the point over \(w\) of the
image of \((0,\infty')\) or of \((\infty,\infty')\). A geometric point over
\(\bar s\) is determined by its underlying point. That is the bijection
`infiniteFourierSingularPointsEquiv` of `StationaryPhaseSupportGeometry`.

## Declarations

- `eq_of_isPullback_of_section`: let \(D = X \times_B P\) be a pullback
  square of schemes in which \(P\) has a single point, and let \(s\) be a
  section of \(X \to B\). Two points of \(D\) whose images in \(X\) both
  equal \(s(b)\) are equal. Proof: the base change
  \(s'\colon P \to D\) of \(s\) makes the square
  \(P \to D\), \(P \to B\), \(s\), \(D \to X\) a pullback. This follows
  from `IsPullback.of_bot`, since the composite square is the identity
  square of \(P \to B\). Then `Scheme.exists_preimage_of_isPullback`
  lifts both points to \(P\).
- `isPullback_infiniteFourierSpecialToSource`: the special fibre is the
  base change of \(D\) along \(\bar s \to \operatorname{Spec} k\), with
  structure map `infiniteFourierSpecialStructure`. It pastes the four
  defining pullback squares.
- `subsingleton_strictResidueSpec`: \(\bar s\) has a single point, because
  the strict residue ring is a field (`isField_strictResidueRing`).
- `infiniteFourierSpecialToSource_globalStrictPoint_zeroInfinity` and
  `infiniteFourierSpecialToSource_globalStrictPoint_infinityInfinity`:
  the images in \(D\) of the geometric points over \((0,\infty')\) and
  \((\infty,\infty')\) are `endProjectivePoint k .zero` and
  `endProjectivePoint k .infinity`.
- `gmOriginSingularPoint` and `gmInfinitySingularPoint`: the two images
  as elements of `infiniteFourierSingularPoints k (gmOpen k)`. The origin
  of the chart is not in \(\mathbb G_m\)
  (`endTraitToChart_closedPoint_not_mem_basicOpen`), and \(\infty\) is not
  in the affine chart (`ProjectiveLine.range_infinity`).
- `eq_endProjectivePoint_of_not_mem_range_gmOpen`: a point of \(D\)
  outside the image of \(\mathbb G_m\) is `endProjectivePoint k .zero` or
  `endProjectivePoint k .infinity`. In the affine chart this is
  `eq_fourierPoint_zero_of_not_mem_gmOpen`. Outside the chart it is
  `ProjectiveLine.range_infinity` with `endProjectivePoint_infinity`.
- `eq_of_infiniteFourierSpecialToSource_eq_section`: two points of the
  special fibre over the same \(k\)-rational point of \(D\) are equal.
  This is the first item applied to the pullback square of the second.
- `infiniteFourierGmSingularPoints`: the proposition. Its first clause is
  the third component of `gmOriginSingularPoint`. For the second clause,
  let `x` be a singular point and \(z\) its value at the closed point of
  \(\bar s\). The image of \(z\) in \(D\) is \(0\) or \(\infty\). In the
  first case the rational section through \(0\) is
  `endClosedPoint k ≫ endTraitToProjectiveLine k .zero`; in the second
  it is `ProjectiveLine.infinity`. The previous item shows that \(z\) is
  the value of `gmOriginSingularPoint` or `gmInfinitySingularPoint`.
  Injectivity of `infiniteFourierSingularPointsEquiv` then identifies
  `x` with that singular point.

The helper lemmas on the images of the closed pairs and the pullback
square repeat private lemmas of `LocalFourierInfinityFactors` and
`StationaryPhaseSupportGeometry`, which other modules cannot import.
