# Choosing the unitary family

Use `OrbitRepresentatives.choose` for `unitaryAdjoint` and the inclusion
of the Lie algebra into matrices over the quadratic extension.
`unitaryNilFinite` gives finiteness of the nilpotent orbit set.

With power exponent $n$, require a representative to be the transpose
of `upper t` for an everywhere nonzero tuple $t$. For each nilpotent
$Y$ with $Y^n\ne0$, `unitaryPrincipal` gives a unitary $g$ with this
property for $g^{-1}Yg$. The action by $g^{-1}$ therefore supplies the
point needed for the choice argument, which preserves $X$ at its index.
