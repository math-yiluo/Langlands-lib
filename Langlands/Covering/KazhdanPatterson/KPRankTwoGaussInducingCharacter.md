# The prescribed Gauss character on the rank-two power center

In the case \(r=2,\ c=0\) used in §II.3 of *Metaplectic forms*, the power
center projects to diagonal matrices whose entries are adelic \(n\)-th
powers. `kpRankTwoPowerIdeleCoordinate` records each of these entries in the
power subgroup. Its continuity follows from the continuity of the projected
matrix entries and the corresponding entries of the inverse matrix.

The inducing character `kpRankTwoGaussInducingCharacter` starts with a
genuine character \(\kappa\) of the power center. It multiplies \(\kappa\)
by the inverse descended Gauss character on the first coordinate and by
the inverse norm of that coordinate. The extra factors are trivial on the
coefficients and on principal diagonals, so this preserves the Eisenstein
character conditions.

If \(\kappa\) is unitary and the Gauss character has absolute exponent
\(\sigma\), the real inducing exponent is \((\sigma-1,0)\). The computation
uses the Gauss Hecke character on a root of the first power idele. If
\(\kappa\) is trivial on power coroots, the inducing character has root
character \(\chi^{-1}|\cdot|^{-n}\), where \(\chi\) denotes the Hecke
extension. The coroot formula follows by evaluating the first power
coordinate at \(x^n\) and applying the Borel twist formula. For the
Weil-symbol cover the root power element equals the canonical power coroot
lift, so this is also the root character in the Eisenstein continuation.

[Kazhdan and Patterson, *Metaplectic forms*, §II.3, pp. 130–132.](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
