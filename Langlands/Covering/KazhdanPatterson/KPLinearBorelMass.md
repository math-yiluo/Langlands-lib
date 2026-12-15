# The rank-two Borel mass at infinity

Embed the infinite adelic group of $\mathrm{GL}_2$ into the full adelic group
with finite component one. Let $H$ be the difference of the logarithms of
its two Iwasawa norms in upper triangular order. This is
`kpRankTwoArchHeight`. For a Haar measure $\mu$ on the infinite group
and a Borel probability measure $\rho$ on its standard maximal compact,
`kpRankTwoBorelMass` is
$$\int_{K_\infty\times\mathbb R}\left|\int_{G_\infty}
\phi(g)\exp((1/2-2\pi i s)H(kg))\,d\mu(g)\right|^2\,d(\rho\times ds)(k,s),$$
viewed as a complex number.

The height is continuous because the two norms are continuous positive
units. It vanishes on the standard maximal compact by the Iwasawa formula
on Borel times compact elements. To shift it by $t$, use the archimedean
part of the diagonal matrix obtained by applying `IdeleAbsoluteValue.normSection`
to $e^t$ and $1$. Its finite component is one. Multiplicativity of the
Iwasawa norms under left Borel multiplication and `full_normSection` give
increments $t$ and $0$ in the two coordinates. This proves
`exists_kpRankTwoArchHeight_shift`.

The internal consequence `kpRankTwoBorelMass_unbounded` applies
`kpHeightSection_unbounded`. For every positive $R$ some smooth compact
kernel has mass of modulus strictly larger than $R\|\phi\|_1^2$. The measure
$\rho$ may in particular be Haar probability. This result gives a concrete
functional for the signed ordinary test construction. Relating it to an
orbital integral requires a further identity.
