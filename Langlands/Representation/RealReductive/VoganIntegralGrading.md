# Integral replacement of a real adjoint grading

Suppose a finite-dimensional real Lie algebra has a positive adjoint form
and the adjoint action of an element $T$ of its complexification has an
eigenbasis $b_i$ with real weights $d_i$. `exists_integral_adjoint` gives
an element $H$ whose adjoint action is diagonal in the same basis with
integer weights. Its zero space is that of $\operatorname{ad} T$, and a
basis weight is positive for $H$ exactly when it is positive for $T$.

The construction is internal. It allows the real grading of a theta-stable
parabolic in `thetaParabolicCenterProjection` to be used with the integral
grading hypothesis in `parabolicCenterProjectionFinite`. The application
is to central characters in the comparison of summands of Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421.

`IntegralOn d f` requires that the additive map $f:\mathbb R\to\mathbb R$
take integer values on this family and $f(d_i)d_i>0$ for every nonzero
weight. `exists_integral_exponent_coordinates` from
`SplitComponentIntegralWeights` writes the original weights as a real
linear combination of the values of additive maps that are integral on
the family. The coefficients preserving the strict inequalities form a
nonempty open set. Choose rational coefficients there and multiply by a
common positive denominator. This gives `exists_integralOn`. The sign
condition concerns just the given finite family.

`regrade` is diagonal with values $f(d_i)$. Eigenvector coordinates show
that it acts on every original $c$-eigenvector by $f(c)$. The bracket of
two basis vectors has weight the sum of their weights when nonzero, so
additivity implies the derivation rule on the basis and hence everywhere.
The zero eigenspace is preserved because $f(0)=0$ and none of the nonzero
basis weights becomes zero. In particular the derivation kills the image
of the real center. The inner derivation theorem
`IsPositiveAdjointForm.exists_eq_ad_of_complex_derivation` supplies $H$.
