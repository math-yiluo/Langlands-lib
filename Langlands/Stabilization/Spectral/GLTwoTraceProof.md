# Inverting the rational GL₂ exchange trace

`glTwoTrace` proves [GLTwoTraceStatement](GLTwoTrace.md) for the proper term of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206, at height zero. It uses `glTwoSeparation` for the common
Borel data, the rational diagonal image and the unique regular exchange pair.
Only these structural conclusions of `GLTwoSelected` enter `exchangeTrace`.

## The inducing Levi

`isTorus_of_diagonal` applies `MeasuredGLTwo.leviIso` to the equality of
rational images. Composing with `MeasuredGLTwo.diagonalIso` identifies
the inducing Levi with $\mathbb G_m^2$. Since the Levi index is `Unit`,
this accounts for every inducing group in the family.
`compactCanonicalQuotient_of_torus` first obtains compactness of the
norm-one rational quotient from `hasCompactNormOneRationalCover_of_isTorus`.
The inclusion of norm-one representatives gives the homeomorphism
`canonicalNormOneQuotientHomeomorph`, which transports this compactness
to the canonical quotient.

In `exchangeTrace`, `canonicalDiscreteTraceClass_of_compact` supplies the
Levi estimate. `InducingParabolic.inducingTrace` gives the induced spectral
count. These steps discharge all trace hypotheses for the proper term.
The additional canonical trace estimate on $GL_2$ enters only in the
application of `ProperFamily.separates_of_traces` to full selected separation
and the fixed-radius result.

## The two factors

For both twists the [exchange coefficient](GLTwoCoefficientProof.md)
is $2^{-1}|{-2}|^{-1}=1/4$. The first factor is the reciprocal of the
rational Weyl order, in the convention of [properTrace](ProperTraceProof.md).
The second comes from the action of $u-1$ on the Levi height line modulo
scalar heights. The separate central determinant normalizes the slice test
$k$. For every ordinary height coordinate `ordinaryDatum.splitTest_zero`
gives $k=f$. For the pinned twist `Datum.splitTest_zero` and
`Pinned.determinant` give $k=f/2$.

For any `CompactTest` and distinct label family, `properTrace` supplies
the exchange trace norm bounds and absolute convergence across labels.
At the reference label $s$, let $Z_s(p)$ be the exchange compression and
$X(k)$ the corresponding compression on the zero fibre. Rewriting the
slice test as $k$ in the inversion formula and applying `singleSum` to
the weighted sum gives

$$
\int\operatorname{tr} Z_s(p)\,dp=\operatorname{tr}X(k),\qquad
\int\mathrm{mwSum}(p)\,dp=\tfrac14\operatorname{tr}X(k).
$$

The second equality holds for every realizing transfer and standard
return map.
