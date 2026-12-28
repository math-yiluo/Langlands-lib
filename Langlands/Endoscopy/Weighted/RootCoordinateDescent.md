# Root coordinates at intermediate fields

Consider the unramified root pair of discriminant order two in
Halleck-Dubé, Lemma 16.21, pp. 159–160. To separate representatives
at a finite splitting field, one needs to detect a simple pole there.
The following construction is derived for this purpose. It works for
any root of the pinned Levi, independently of the discriminant.

Write \(\Omega=F^{\mathrm{sep}}\). Fix root maps with all scaling
coefficients one and a root lift in `A.fixedIntegral` as in
`UnramifiedRootLift`. For an intermediate field \(E\) with
\(\operatorname{Gal}(\Omega/E)\leq\ker\pi\), `upperAt` evaluates
the transported upper coordinate on \(E\) as a rational point of the
base change of the Levi to \(E\).

Indeed, `upper_transport` shows that the geometric point at \(s\in E\)
is fixed by this subgroup. Every affine coordinate belongs to \(E\) by
the fixed field theorem. Thus the point descends, and injectivity of
`towerPoint` makes the descended point unique. The identity
\(x(s)^{-1}x(t)=x(t-s)\) follows by checking it after this injection.

For a finite unramified stage \(Q\) covering the quotient, the required
subgroup inclusion follows by reversing the inclusion of fields, since
the kernel is closed. For any affine group with an integral model,
`towerPoint_stage_integral_iff` tests membership of a stage point in
the model by membership of its geometric image in `modelPoints`.
It compares evaluations of each model coordinate using the valuation
criterion `UnramifiedStage.integral_iff`.

For an integral pinning this test and `upper_integral_iff` give
`upperAt_integral_iff`. A point of the upper coordinate is integral for
the base changed Levi model exactly when its scalar is integral in the
stage field. In particular `upperAt_pole` excludes every parameter of
order \(-1\). This supplies the subtraction and pole conditions of
`ToralPoleLine` without requiring an integral diagonalizer.
