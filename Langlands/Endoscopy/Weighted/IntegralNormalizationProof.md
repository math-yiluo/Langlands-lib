# Scaling weighted integrals on a common left quotient

`Langlands.Endoscopy.Weighted.integralNormalization` proves
[`IntegralNormalizationStatement`](IntegralNormalization.md). It combines the
scaling law for compatible quotient measures with the transport law for the
volume of the projected convex hull.

## The quotient measure

Both normalizations use the same space $H\backslash G$. Write $dg'=a\,dg$
and $dh'=h\,dh$. Applied to the two compatibility hypotheses,
[`IsCompatible.smul_eq_smul`](../../Analysis/Local/QuotientCompatibleScaling.md)
gives $h\nu'=a\nu$. Since $h>0$, multiplying by $h^{-1}$ yields
$\nu'=(a/h)\nu$. This uses the right invariance assumed for the subgroup
measures, together with finiteness on compact sets and positivity on nonempty
open sets for $dh$.

## The product and its integral

Fix a coset $x$. The same translation $t(x)$ applies to every vertex there.
With $d=\dim_{\mathbb R}V$ and $\mu'=c\,e_*\mu$,
[`weightTransport`](WeightTransportProof.md) gives

$$
 v_{\mu'}\big((t(x)+r e(Y_i(x)))_i\big)=c r^d v_\mu(Y(x)).
$$

Multiplying by $f'(x)=b f(x)$ and regrouping in $\mathbb C$ gives the
function identity $F'=kF$, where $F$ and $F'$ are the two `arthurIntegrand`
functions and $k=c b r^d$. In particular $k$ is independent of $x$ even when
$t$ varies.

Starting from the assumed integrability of $F$ against $\nu$,
`Integrable.const_mul` gives integrability of $kF$ against $\nu$.
`Integrable.smul_measure_nnreal` then gives integrability against
$(a/h)\nu$. The function and measure identities identify this with the
required integrability of $F'$ against $\nu'$. No separate integrability of
the weight or the test is needed.

Finally `integral_smul_nnreal_measure` takes the quotient multiplier outside
the Bochner integral and `integral_const_mul` takes out $k$. Converting the
real scalar action on $\mathbb C$ to multiplication gives

$$
 \int F'\,d\nu' = \frac{a}{h}\,k\int F\,d\nu
 = \left(\frac{a}{h} c b r^d\right)\int F\,d\nu.
$$

The last multiplier is `normalizationFactor a h c b r d` cast to $\mathbb C$.
