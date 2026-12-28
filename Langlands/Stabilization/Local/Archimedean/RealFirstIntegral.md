# The real compact weighted integral for one Levi datum

`realFirstIntegral` implements the first definition in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.6.10,
pp. 1099–1100. It applies before the sum over elliptic Levi data. Given
one such datum, the system `S` and family `F` index the ambient stable
subtractions and the relevant elliptic parameters. In fixed measure
coordinates the formula is

$$
{}^c I^E(M',\delta,f)=\sum_s i_s\,{}^c S^{G'(s)}_{M'}(\delta,f^{G'(s)}).
$$

The coefficient is `EndoscopicFamily.coeff` and the stable compact integrals
are those of IX.6.5. Each ordinary input uses `RealIntegralNode.onTest`, the
compact recursion on the pairing characterized by `weightedJ` on normalized
orbital generators. `D` is the common orbital span at the bottom Levi. The
sum uses chosen linear representatives on that span. In the application the
distribution is stable and regular for the ambient space. The condition for
independence of representatives is descent for this distribution in each
summand. The formula accepts ordinary or K-space input test classes `C.Q`
when the corresponding transfer data are given.

For the identity Levi datum in the quasisplit inner case,
`realPrincipalIntegral` uses the stable subtraction on ordinary classes at the
identity and adds the proper summands. It equals the ordinary compact integral,
including on an arbitrary original test.

`RealFirstIntegralStatement` assumes the indicated ordinary and stable
compact integral results, the weighted span comparison, the endoscopic
family identities, the orbital bounds on the original weighted rows and
descent of each ordinary compact integral to its test quotient. It asserts
linearity in the distribution, membership in `realWeightedSpan`, the compact
orbital support bound on the Levi of the datum, the formula under descent,
and the identity case above. Comparing the sum over Levi data with the
ordinary K-space integral is a separate assertion of IX.6.10.
