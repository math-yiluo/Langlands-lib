# The orbit map of the negative-line ball and its frames

`harrisOrbitMap d` sends an ambient matrix tuple \(a\) to the normalized coordinates of the
last column of its distinguished component, \(a\mapsto\) `harrisBallCoordinates (a d, 0)`.
It is the fractional image of the origin. The formula is smooth on the open set
`harrisOrbitDomain r I d` where the last diagonal entry is nonzero. On the norm-one group it is
the orbit map \(g\mapsto g\cdot 0\) of the negative-line ball
(`harrisOrbitMap_harrisUnitaryMatrix`). Left multiplication by \(h\) becomes the fractional
action `harrisBallMap h` on affine coordinates (`harrisOrbitMap_mul`). Right multiplication by
the compact stabilizer leaves the orbit map unchanged (`harrisOrbitMap_mul_compact`).

The frame `harrisBallFrame g` is the real-linear map
\(Y\mapsto D(\text{orbit map})(g)(gY)\) on ambient tuples. By the chain rule it is the
velocity at \(t=0\) of \(t\mapsto g\gamma(t)\cdot0\) for a curve with \(\gamma(0)=1\) and
\(\gamma'(0)=Y\) (`hasDerivAt_harrisOrbitMap_comp`,
`IsHarrisUnitaryTangent.hasDerivAt_harrisOrbitMap`). Differentiating the identities of the
orbit map gives the transformation rules of the frames:

- `harrisBallFrame_mul`: the frame at \(hg\) is the derivative of the action of \(h\) applied
  to the frame at \(g\);
- `harrisBallFrame_mul_compact`: for \(k\) in the compact subgroup the frame at \(gk\) is the
  frame at \(g\) composed with \(Y\mapsto kYk^{-1}\);
- `harrisBallFrame_eq_zero`: the frame vanishes on model tangents \(Y\) whose distinguished
  component commutes with the signature matrix \(J\). The curve \(\exp(tY)\) then lies in the
  compact stabilizer, so the orbit of \(g\exp(tY)\) is constant;
- `harrisBallFrame_one_apply`: at the identity the frame takes the entries of the last column
  of the distinguished component above the diagonal, computed along the line \(1+tY\).

`harrisBallLift` lifts an affine tangent vector \(w\) at the origin to the model tangent that
is the Hermitian block matrix \(\begin{pmatrix}0&w\\w^*&0\end{pmatrix}\)
(`harrisBallLiftMatrix`) at the distinguished index and zero elsewhere. It is a right inverse
of the frame at the identity (`harrisBallFrame_one_harrisBallLift`). For every model tangent
\(Y\) the defect \(Y-\operatorname{lift}(\operatorname{frame}Y)\) commutes with \(J\)
(`harrisBallLift_sub_commute`). So the frame at the identity identifies the model modulo the
compact Lie algebra with the tangent space of the ball at the origin.

The frames realize, on the ball, the identification of tangent spaces of the group with
\(\mathfrak g_0\) by left translation and the projection of the group onto the symmetric space
used in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition, VII.2.4–2.5, printed p. 141 (retained source `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`).
