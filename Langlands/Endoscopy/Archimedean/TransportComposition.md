# Composition of positive transports for full Levi data

`Induction.TransportCompositionStatement` concerns three normalized induced models
with full Levi representations and complex parameters. Suppose the first transport
uses an automorphism $a$, character $\omega$ and inducing isometry $L$, and the
second uses $b,\chi,K$. For any character $\kappa$ satisfying
$\kappa(x)=\chi(a(x))\omega(x)$, the composite is a positive transport for
$b\circ a,\kappa,K\circ L$. The assertion concerns given positive unitary transports.
It makes no existence claim for general complex parameters.

This is a consequence of the section formula in `Induction.TransportData.IsTransport`,
used here for the inducing construction of Mœglin–Waldspurger IV.1.2, p. 429,
and Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41.
With left translation, the two inverse character factors on sections multiply to
$\kappa(x^{-1})$, and the two positive normalization constants multiply. This
explains why no extra circle scalar occurs in composition.
