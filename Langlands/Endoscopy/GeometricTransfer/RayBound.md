# Bounded inverse factors on real regular curves

The root calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.13, pp. 104–105, separates a smooth multiplier from a product of root terms. This module extracts an estimate for use in the infinitesimal inversion argument of I.5.9, p. 139.

`InverseBounded δ` asks for a uniform bound on $|\delta(t)^{-1}|$ for sufficiently small positive $t$. It holds for unit phases, is preserved by eventual equality and multiplication, and gives an $O(1)$ estimate after multiplying the inverse by any constant. In Lean inversion is total at zero. The estimate alone does not imply nonvanishing, which is a separate property of the regular matching block.

The zero-extended phase has norm at most one, by division by the norm away from zero and direct calculation at zero. `Root.norm_inverseII_le_one` checks the two root types and each choice of dual root value. Consequently in `Branch.Chart.norm_inverse` the norm of the full inverse factor on the regular locus is bounded by the norm of the smooth multiplier. The finite product estimate also applies to an empty root system.

`Branch.Chart.inverseBounded` takes a parameter curve tending to zero from positive times and eventually lying in the chart's regular set. A smooth representative of the multiplier is continuous at zero, so its norm is eventually bounded by its norm there plus one. Pulling this estimate and the root estimate back along the curve proves the required bound. This argument assumes the chart identities for the given factor.
