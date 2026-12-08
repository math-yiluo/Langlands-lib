# Holomorphy of the ordinary block-swap integral

Let \(F\) be a number field and let \(g\) be an adelic point of
\(\mathrm{GL}_{r+t+2}\). The kernel `blockSwapTwistedKernel φ s g`
evaluates the twisted section at \(w u(Y)g\), where \(Y\) is a
\((t+1)\times(r+1)\) adelic matrix. The real function `blockSwapLogHeight`
is the logarithm of the norm of the height power at parameter \(1\).
In a parabolic Iwasawa decomposition \(g=p k\), its value is
\(\log(\delta_P(p))/(r+t+2)\).

`differentiableOn_integral_blockSwapTwistedKernel` takes a measure \(\mu\)
on the Borel space of adelic matrices and an open parameter set \(O\).
If the kernel is integrable for \(\mu\) at each parameter in \(O\), its
integral is holomorphic on \(O\).

`exists_differentiableOn_integral_blockSwapTwistedKernel` assumes that
the additive adele quotient of \(F\) is compact and that \(\phi\) is a
cuspidal-pair section. It gives one right half-plane of holomorphy for
all standard compact evaluation points \(g\) and all measures dominated
by `rectangleMeasure F (t + 1) (r + 1)`. This includes the full measure
and its restrictions.

## Proof

Iwasawa decomposition writes the height power at \(s\) as
\(\exp(s\,\operatorname{blockSwapLogHeight}(g))\). The height at \(1\) is
continuous and has positive norm, so its logarithm is continuous.
Composition with the open-cell evaluation map makes the exponential
coefficient measurable on the matrices.

The proof applies `differentiableOn_integral_mul_cexp_pairing` to the
parameter space \(\mathbb C^1\), on the inverse image of \(O\) under
evaluation at the only coordinate. Pullback by the map taking \(s\) to
the constant one-coordinate vector gives the desired holomorphic
function. The half-plane result uses the ordinary absolute convergence
bound and passes integrability to each dominated measure.

## Origin

The parameter twist and its Iwasawa evaluation use `heightPower` from
`CuspidalPairEisensteinSeries`. The proof specializes the
holomorphy theorem for exponentially twisted integrals in
`TwistedIntegralContinuation` and uses the right-half-plane integrability
theorem in `GeneralLinearResidualBlockSwapConvergence`.
