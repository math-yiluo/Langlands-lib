# The scalar of an admissible triple

`DescentScalarStatement` compares the scalar in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.8, pp. 827–830 with the auxiliary distribution of VII.3.2, p. 789. It keeps all other normalizations fixed.

## The endoscopic coefficient

For a proper term, `numbers` reads the determinant $d$, ordinary Tamagawa numbers $\tau,\tau_H$ and component orders $n,s$ from the same global datum as `Coefficient.mwCoefficient`. The orders are those of `centralQuotient` and `overlap` in the coefficient comparison. `Regular` requires a reductive matrix model and a diagonal Cartan in the sense of that comparison. In the principal case the coefficient and the outer order are one, the determinant and component orders are one, and the two Tamagawa numbers are the same nonzero number. The first assertion gives $\tau_H\ne 0$ and

$$
i\,|\mathrm{Out}|=d^{-1}\tau\tau_H^{-1}n^{-1}s.
$$

This is the coefficient recalled on p. 830 from VI.5.1, before multiplication by the Weyl and chamber factors.

## Which component factors cancel

Take one admissible triple with source pair $q$. Write $m$ for its chamber stabilizer order, $v$ for the common split covolume and $r_2$ for the evaluation on the simply connected group in the second slot of the nonstandard comparison. Put $b=\tau_H v^{-1}r_2$. The hypotheses identify the child Tamagawa number with the ambient number in the centralizer model, the common constant with $C=d^{-1}\tau v^{-1}n^{-1}s$, and the central Weyl group with the Weyl group in the descent family. They include the covering identity

$$
\tau(H_\epsilon)^{-1}S_{H_\epsilon}(SA_{\rm unip},g_\epsilon)=v^{-1}r_2
$$

for the transferred test. This last equality is a separate geometric input. It uses the same measures and test on both sides of the comparison.

The component and chamber statements identify $m$ with the number of fixed geometric components. For any compatible auxiliary lift, `LiftComparison` puts $k=|\operatorname{Fix}(X'_1)|$ and $l=|\Xi_{\epsilon_1}^\Gamma|$. Equation (3) gives $kl=m$. The reciprocal factor on p. 828 gives $k^{-1}l^{-1}b=m^{-1}b$. A positive upstairs power gives $k^{-1}lb=l^2(m^{-1}b)$. This last value agrees with the downstairs auxiliary evaluation exactly when $k=1$ or $b=0$.

The Library's `CentralizerModel.factor` uses the positive downstairs power printed on p. 789. Thus the value at the transferred test is $m^2(m^{-1}b)$, and the actual `Torus.contribution` is

$$
m^2\,C\,|W^{\bar H}|\,r_2.
$$

The unweighted evaluation agrees with the reciprocal expression exactly when $m=1$ or $b=0$. In either case the hypotheses imply `DescentIndividual.Factors`. The comparison does not settle the choice of normalization for different measures, nor assert the covering identity or the triviality of the fixed component group.
