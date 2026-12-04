# The differentiated right action on the smooth norm-one quotient

The operator `harrisUnitarySmoothRealDerivative` differentiates right
translation along the matrix exponential. To prove that the derivative
remains smooth, the proof extends a smooth quotient function locally to the
ambient matrix algebra. Near a point \(x\), the extension sends an ambient
matrix \(a\) to the value at the coset of
\(\exp(\operatorname{pr}_{\mathfrak g_0}\log(ax^{-1}))x\). The logarithm is
smooth on its open domain and lies in the exponential Lie model when
\(a\) comes from the group. The resulting extension agrees there with the
original smooth function. Applying the same extension at each point of an
exponential pullback shows that the pullback is smooth throughout its model
space (`contDiff_harrisUnitarySmoothQuotient_exp`). By
`harrisUnitarySmoothRealDerivative_apply`, the value of the real operator at a
coset is the derivative at \(t=0\) of
`harrisUnitarySmoothRightAction` along \(\exp(tY)\).

For an ambient extension \(F\), differentiating along the curve \(g\gamma(t)\)
with \(\gamma'(0)=Y\) gives \(DF(g)(gY)\). This holds for every entrywise
tangent curve and identifies the pointwise derivative with the derivative
along a linear vector field on matrices. The commutator calculation in
`SimilitudeCalculus.fieldDerivative_commutator` gives
\(D_YD_Z-D_ZD_Y=D_{YZ-ZY}\). Smoothness of the ambient derivative and
agreement on the group give smoothness on the Library's original carrier.

`harrisUnitarySmoothLieAction` extends the action complex linearly. The real
part of \(X\) is \((X-\sigma X)/2\) and the imaginary part is the real part
of \(-iX\). Both lie in the exponential Lie model, so their decomposition
spans `HarrisUnitaryLieAlgebra` over \(\mathbb C\)
(`harrisUnitaryLieModel_span`). On a model element the complex operator is the
real one. Since both sides of the bracket identity are complex bilinear,
induction over the span extends the commutator identity to the complexified
Lie algebra. The theorem
`isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction`
proves the derivative relation for `harrisUnitarySmoothRightAction`.
The construction applies to any subgroup used in the left quotient.

The right differentiation convention and action on functions are those of
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, VII.1.6 and VII.2.3,
printed pp. 139–140. The source ID is
`borel-wallach-2000-continuous-cohomology-2nd-ed` and the retained PDF SHA-256
is `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.

`harrisUnitaryRealDerivativeLinear` collects the real directional derivatives into a real-linear map to the complex endomorphisms of the smooth quotient functions.
