# Subtracting the link formulas

`LinkPair` puts the ordinary link of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.1.9(3), p. 955, and the endoscopic
link of VIII.4.1(i), pp. 970–972, on the same finite interval of Levi spaces.
It uses the compact and almost compact orbital quotients of `LeviChart`.
The family `Γ` indexes the geometric distributions under consideration, with
the regularity required for the endoscopic link. The weighted forms on every
proper Levi agree by the induction hypothesis of II.1.16(i), and above the
bottom Levi the two theta maps agree by VIII.3.8 for smaller pairs. At the
top both theta maps are the inclusion of compact classes.

Write $\varphi={}^c\theta_M^G(f)-{}^c\theta_M^{G,\mathcal E}(f)$, the value
of `difference`. `WeightedDifferenceStatement` gives `DefectFormula`
\[
 I_M^{G,\mathcal E}(\gamma,f)-I_M^G(\gamma,f)
 = {}^c I_M^{G,\mathcal E}(\gamma,f)-{}^c I_M^G(\gamma,f)
   + I^M(\gamma,\varphi).
\]
The additional condition `Stabilized` is exactly VIII.4.3(1), p. 973, for
`Γ`. Under this condition the formula gives `CompactIdentity`, equation (2)
of VIII.4.3, pp. 973–974.

## Sign in the calculation at infinity

The display after VIII.4.4(5), p. 977, defines the correction with the
opposite sign. Here the sign follows from the two links and is consistent
with VIII.4.3(2). In the endoscopic compact integral minus the ordinary
compact integral the bottom contribution is $I^M(\gamma,{}^c\theta_M^{G,
\mathcal E}(f)-{}^c\theta_M^G(f))$. Moving it to the other side gives the
plus sign with $\varphi$ as defined here. This keeps the defect in the order
specified by VIII.4.4(1), p. 975. The existence assertion VIII.4.4(4) on
p. 976 requires only a representative.

## Support

`Support` gives the compact bounds of VIII.1.9(2) and VIII.3.9, invariance
of height under the action used for saturation, and detection of orbital
values by the allowed distributions at a fixed height. For a restricted
family the last condition is a density input. `AtInfinity` asserts that
$\varphi$ represents the defect on supports disjoint from the saturation of
a compact set, without `Stabilized`. With `Stabilized` the same support bound
leaves only finitely many possible nonzero heights of $\varphi$.
`OrbitalChart.CompactClassStatement` is assumed to conclude `CompactDifference`,
membership in the image of the compact classes. This is the compactness step
of VIII.4.3 on p. 974.
