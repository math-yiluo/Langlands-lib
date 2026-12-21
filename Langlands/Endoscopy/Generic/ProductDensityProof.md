# Matching the normalization of the product chart

`productDensity` proves `ProductDensityStatement`. For the centered chart
$e$, write $E_e(s,s')=e^{-1}(e(s)e(s'))-(s+s')$, and define $E_b$ likewise.
The multiplication error in the product chart $c=e\times b$ is

$$E_c((s,t),(s',t'))=(E_e(s,s'),E_b(t,t')).$$

Each component is a composition with a continuous linear projection grouping
the two $S$ entries or the two $T$ entries. The strict chain rule and the
`ChartAddition` hypotheses give derivative zero at the origin for both
components, hence for the pair. The product chart sends zero to the identity.
Since the maximum metric on the product of the two proper ultrametric spaces
is again proper and ultrametric, `chartVolume` supplies an additive Haar
measure $\mu$ on $S\times T$ and a left Haar measure $\nu$ on $G\times H$
with $\nu(c(K))=\mu(K)$ for all compact $K$ in one neighborhood of zero.

The prescribed Haar measure $\alpha$ on the group is a positive scalar
multiple $a\nu$ by uniqueness of Haar measure. This applies to the given
measurable spaces because both are Borel. Thus $\omega=a\mu$ is an
additive Haar measure and

$$\alpha(c(K))=a\nu(c(K))=a\mu(K)=\omega(K)$$

on the same neighborhood. This is `ChartDensity` for the prescribed measure.
