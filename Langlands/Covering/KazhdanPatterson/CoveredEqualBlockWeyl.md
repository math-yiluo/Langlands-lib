# The signed Weyl action in the covered equal-block Levi

Work over a nonarchimedean local field \(F\) with a central cocycle extension
of \(\mathrm{GL}_{2r}(F)\) by \(\mu_n(F)\), where \(r>0\) and \(n\) is nonzero
in \(F\). The comparison of block inclusions uses the supplied cocycle
comparison on the whole block Levi.

Conjugation by the signed block swap interchanges the two linear Levi
coordinates. The full preimage of that Levi is therefore preserved. The
actual group automorphism `kpSignedBlockConjugation` is induced by the
normalizer action of the lifted signed swap. It preserves the preimage of
the determinant-power Levi and fixes the ambient center.

The conjugate of an individual covered block inclusion and the other
individual block inclusion induce identical maps on the coefficient group
and on the linear group. Their comparison cochains thus have a ratio that
is a character of the individual general linear group, with exponent
dividing the cover degree. The character is trivial on the determinant-power
subgroup by the blockwise character calculation in `BlockPowerComparison`,
applied to the first coordinate character on the equal-block Levi. Consequently
the inclusions agree exactly at all such inputs. This is the block
interchange of Kaplan–Lapid–Zou (2023), §6.3, equation (6.8), p. 1077, which
underlies the Weyl compatibility of their Proposition 4.13 used in §6.1.
