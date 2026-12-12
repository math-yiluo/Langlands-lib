# Archimedean differentiation of adelic integrals

For a map \(a:\Omega\to E\), a measure \(\mu\) on \(\Omega\), and a
complex-valued function \(\phi\) on a group \(E\), `integralLeftTranslations`
assigns to \(e\) the Bochner integral \(\int_\Omega \phi(a(x)e)\,d\mu(x)\).
The total Bochner integral has value zero at a nonintegrable input.
For the raw long intertwining integral, \(a(x)\) is the lifted inverse
long Weyl element times the lift of the unipotent element with coordinate
\(x\), and \(\mu\) is the additive measure on those coordinates.
`KPAdelicLongIntertwiningSmoothness` uses this specialization before
applying the separate height normalization. See Kazhdan and Patterson,
*Metaplectic forms*, §II.1, pp. 109–110.

The theorem `archimedeanSmooth_weightedIntegral_of_dominated_envelopingDerivatives`
assumes a covering projection that is a local homeomorphism, an
archimedean-smooth \(\phi\), almost-everywhere strong measurability of
each weighted differentiated integrand, and an integrable bound for each
weighted enveloping derivative uniform over compact sets of right arguments.
The weight depends only on the variable of integration.
The lift through the identity gives an open archimedean chart in the
cover. The singleton case of `archimedeanLift_tsum_smooth` applied to the
scalar multiple of \(\phi\) identifies the invariant derivatives there
by left multiplication by the real Lie
generators in the enveloping algebra. The image of each compact chart
neighborhood gives the uniform bound needed to differentiate under the
integral. The identity operator then gives smoothness of the original
integral on the chart. A cutoff extends that germ to the smooth
function required by the archimedean slice.
`archimedeanSmooth_integral_of_dominated_envelopingDerivatives` takes the
weight identically equal to one.
