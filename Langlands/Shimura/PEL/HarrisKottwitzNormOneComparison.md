# The norm-one adelic group of the Harris similitude group

For the rational similitude group of a division datum, the rational
character group restricts injectively to the character group of the scalar
torus. The multiplier is a nonzero character, as evaluation on a real
scalar of size two gives four. The character group of the scalar torus
is \(\mathbf Z\). If the restrictions of the multiplier and of another
character have exponents \(m\) and \(c\), respectively, then \(m\) times
the other character equals \(c\) times the multiplier.
`mem_normOneSubgroup_iff_rationalMultiplier` applies the real logarithm of
the idelic character norms to this equality. Since \(m\ne0\), every
character norm is one whenever the multiplier norm is one.

`characterNorm_rationalMultiplier_eq` evaluates the multiplier character
on the real and finite factors of the adelic group. Evaluation commutes
with extension of coefficients, so the two components of the resulting
idele are the chart multipliers. The rational infinite adele norm is
the ordinary absolute value on \(\mathbf R\), and the finite idele norm
is the norm of the finite multiplier.

`normOneAdelicPointsContinuousEquiv` restricts the adelic chart to the
multiplier norm-one subgroup and then divides the real component by its
positive scalar. The inverse restores the scalar determined by the
finite multiplier norm. The rational point formula identifies the image
of each rational point with its normalized real point and its finite
diagonal point. This identifies the rational subgroups and induces
`normOneRationalQuotientHomeomorph` on the left quotients. The rational
subgroup is discrete because the identification is a homeomorphism.

`canonicalNormOneProjection_chart` evaluates the canonical projection
in these coordinates. For an adelic point, the real scalar divided out
by the projection is its real scale divided by the positive scale
prescribed by its finite multiplier. The resulting point has the same
finite component and the same normalized real component. In
`mem_canonicalSubgroup_iff_scalar`, the kernel condition characterizes
the canonical positive subgroup as the positive real scalars with
identity finite component.

`canonicalPositiveRealScalarsEquiv` identifies the intrinsic positive
points of the canonical torus with the multiplicative group of positive
real numbers. The forward map takes the scale of the real component.
The map on intrinsic positive points is a closed embedding into the
adelic group, so continuity of the inverse follows from the adelic
chart applied to a real scalar and the finite identity.
`canonicalPositiveRealScalarsEquiv_chart` gives this pair explicitly
for every intrinsic positive point.

The multiplier describes the norm-one group used to realize the
positive split-centre quotient in Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §4, p. 660. The source identifier is
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
