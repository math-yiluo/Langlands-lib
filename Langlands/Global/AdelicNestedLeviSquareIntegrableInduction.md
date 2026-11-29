# Square-integrable inducing data on the intrinsic nested parabolic

For \(I\subseteq Q\), `NestedLeviSquareIntegrableInductionStatement` takes a
square-integrable inducing form on the ambient parabolic \(P_I\). Its normalized
slice along \(M_Q\) at any relative split point and any ambient compact point
is a square-integrable inducing form on the intrinsic parabolic in \(M_Q\).
The conclusion uses the inherited maximal Iwasawa compact, the restricted
closed matrix representation and the intrinsic canonical quotient measure.

Automorphy and normalized split equivariance follow from
`normalizedNestedLeviSliceInductionData`. By
`isSquareIntegrableInducedForm_iff_normOneLeviSquare`, it suffices to integrate
the absolute square over the inherited compact times the norm-one quotient
of the intrinsic inner Levi.

Fix a point of the inherited compact. Its image in the ambient compact
multiplies the original compact point. The intrinsic inner Levi is
isomorphic to the ambient inner Levi. This identifies its norm-one rational
quotient Haar measure with a positive scalar multiple of the ambient
measure. Rational invariance permits the transported representative.
The chosen split point lifts from \(P_Q\) to the positive split component
of \(P_I\), where the inducing form is equivariant. The two half-modulus
factors contribute a fixed scalar to this slice because the remaining
Levi and compact points have norm one. The ambient norm-one slice is
square integrable at this compact translate.

To integrate over the inherited compact, use the finite-dimensional
span of its right translates of the normalized form. Evaluation on the
inner norm-one quotient maps this span to a finite-dimensional function
space containing the compact family. Every element of the span of this
family is square integrable. In a basis of that span the coordinates of
the family are continuous and bounded on the compact. Multiply each
basis function by its bounded compact coefficient and sum the resulting
square-integrable products. The norm-one characterization then gives the
canonical quotient condition of the intrinsic inducing form.

The normalization uses Delorme (3.5)–(3.6) and Lemma 3.8(iv).
The square-integrable inducing condition is the \(A^2_P\) condition
of §3. [P. Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107](https://doi.org/10.1016/j.aim.2023.109107)
