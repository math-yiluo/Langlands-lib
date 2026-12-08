# Tamagawa densities for the Harris point count

`HasFiniteTraceDensity` specifies the invariant Haar density from the rational pairing
`Tr_{A/ℚ}(XY)/(2n)` on the tangent space by volumes of sufficiently small Cayley boxes.
Here `Tr_{A/ℚ}` is the trace of left multiplication on the underlying rational algebra.
The formula for the box volume is the coordinate volume times the square root of the local
absolute value of the Gram determinant. For the ambient group the tangent space is the
centralizer tangent at the identity.

At the real place the rational pairing is `∑_τ Re Tr(X_τY_τ)` in the Harris matrix charts.
The direction with unit derivative for `log |ν|` is the scalar `1/2`. It is orthogonal to the
skew tangent and has squared trace length `n[E:ℚ]/4`. Dividing by Lebesgue measure in the
character coordinate therefore leaves the trace density on the skew tangent multiplied by
`√(n[E:ℚ])/2`.

`HarrisTamagawaMeasure` combines these local densities with the Artin convergence factors
on the finite restricted product and the rational covolume. Its product normalization at a
compact open level is obtained by dividing the ambient measure by the finite volume of the
level. `centralizerArtinFactors` uses the generated CM subfield and its involution-fixed
subfield to specialize the same Artin factors to a rational centralizer in the division
case.

The multiplier character and the anti-invariant part of the characters of the
centre field \(L\) give the Artin function \(\zeta_{\mathbf Q}\zeta_L/\zeta_{L_0}\),
with \(L_0\) the fixed field of the involution. This is the character module
whose local factors and leading coefficient enter the Tamagawa prescription
of Sansuc, *Groupe de Brauer et arithmétique des groupes algébriques linéaires
sur un corps de nombres*, J. Reine Angew. Math. 327 (1981), §10.2,
printed pp. 73–74.

The Cayley boxes use the normalization in `KottwitzOrbitalCentralizer`. For
the trace densities, character-lattice quotient and convergence factors,
see §§1 and 3.2 of the Library's
[Tamagawa measures and covolumes of centralizers](../../../notes/automorphic/tamagawa-measures-inner-twisting.md).
