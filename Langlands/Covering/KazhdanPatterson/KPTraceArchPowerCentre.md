# Central averages of the complex convolution powers

Let $K$ be totally complex and $v$ an infinite place. Fix trace cover data
$C$ of positive rank and degree $n>0$. Write $s$ for `archTestLift` at $v$,
the splitting used to evaluate `coverTest` on the complex matrix model.
`KPTraceCoverData.archPowerCentre` proves `ArchPowerCentreStatement`.
For Haar measures $m,p$ on the ordinary and covering centres there is a
positive real $b$ such that the two tests

$$\operatorname{centerAverage}_{m,\xi}(\mathrm{linearPower}),\qquad
  \operatorname{centerAverage}_{p,\eta}(b\,\mathrm{coverPower})$$

satisfy `kpTracePlaceMatch` at the star coordinate with coefficient $1$
for every rational $x$ with regular semisimple $x^n$. The two local
characters are continuous, $\eta$ restricts to $C.\varepsilon$ on the
coefficient group, and $\eta(s(a^n I))=\xi(aI)$ for every $a\in K_v^\times$.
The rescaling works simultaneously for all such characters, Haar measures
on the common complex matrix model, radii and convolution indices.

The proof combines scalar translation matching in `KPFixedCentreScalarTransfer`
with `KPTraceArchScalarAverage`. Positive powers of units are surjective
by transport from $\mathbb C$, and the compact support of the target
convolution power bounds the powers of points in the nonzero locus of
`targetPowerPullback`. This gives `powers_average` for the two linear
functions after scalar averaging.

For the covering measure, `archCentreMap` sends $(z,a)$ to
$\operatorname{inl}(z)s(a^n I)$. It is onto because every central element
projects to a scalar and every scalar has an $n$-th root. Its kernel is
finite by the scalar embedding and the finiteness of the roots of unity.
The open mapping theorem gives properness together with these facts.
Thus normalized Haar measure on the coefficient group times the pullback
of $m$ to the units pushes forward to a positive multiple $b p$. In the
integral the coefficient character cancels against the inverse character
of the test. The remaining integral defines a `coverTest` again, so
`coverIntegral_eq` reduces its star orbital integral to the averaged
power pullback. Commutativity of scalars with matrices and the character
identity identify the result with the target in `powers_average`.
