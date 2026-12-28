# Computing the split regular defect on the spherical line

`SL2Check.validation` proves `ValidationStatement` by combining `shell`,
`sphericalStatement` and `chart`. Write $W$ for `traceValue` and fix
$0<R<1/3$. For nonnegative $n$ the monomial $z^n$ is differentiable everywhere.
`traceValue_mean_mul` gives zero for the small-circle mean of $W(z)z^n$.
For nonpositive $n$, rescale the reciprocal circle to the unit circle
and invert its parameter. Since $W(1/z)=W(z)$, the resulting integral
is the small-circle mean with exponent $-n$. Thus `chamber` selects the
vanishing mean at radius $R$ for $n>0$ and at radius $R^{-1}$ for $n<0$.
At the wall $n=0$ both means vanish by `sphericalStatement`, so their
average vanishes too.

In the compact recursion the only strict pair of levels is the torus
below the ambient group. The off-diagonal map in `system` is defined
to be zero, in agreement with the calculation at every height. Hence
the entire lower sum vanishes. The torus row is evaluation by definition.
For the ambient row `chart` evaluates `fromValues` on the mass at $u$,
giving the scalar of the test times `weightedAt u`.

Expanding the well-founded recursion for `StableSystem.subtract` once
at the principal datum produces a sum over the empty type. The sum added
back in `EndoscopicFamily.principal` is empty as well. Flipping the
arguments twice in `EndoscopicFamily.principalIntegral` recovers `ordinary`.
Thus `Epsilon.regularDefect` is zero pointwise on the locus $u\ne u^{-1}$.
The exceptional set in `tests00` is empty, so all scalar test classes are
allowed. The proof that `defectMap` vanishes uses only that the linear map
`(Epsilon.values …).leftInverse` in `Epsilon.epsilon` sends zero to zero.
Evaluating the zero class at each regular point gives the endoscopic
value minus the ordinary value, since those values coincide.

At $u=2$ the height is zero and `weightedAt point` is `weighted`.
Its value $2/3$ gives the compact evaluation $2c/3$ on the test of
scalar $c$. Subtracting the unit-circle mean $-1/2$ before multiplying
by $c$ gives $7c/6$ for both the ordinary and principal endoscopic values.
For $c=1$, `sphericalStatement` identifies the compact coefficient of
`normalizedTrace` at weight $1/2$ with the vanishing coefficient of $W$.
Subtracting this coefficient from `weighted` therefore gives the same
compact evaluation $2/3$.
