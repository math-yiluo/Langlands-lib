# Stable comparison using the original rank-one tests

`ArthurComparisonLaws` is derived from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2(2),
p. 186, II.1.4(2), p. 192, II.1.5(1)–(2), pp. 194–196, II.1.6,
pp. 197–198, II.1.9, pp. 212–213, and II.1.10(8), pp. 217–218.
The comparison is with Arthur, *A stable trace formula I. General
expansions*, §6, centre index on p. 81 and equations (6.2)–(6.3)
on pp. 83–84. The regular support result recalled in MW III.1.1,
p. 314, is not used to infer a singular support identity.

## The family

For residue characteristic \(p\), let \(r(\xi)\) be Arthur's
primitive vector \(\rho^{\rm Art}(\xi,u)\check\xi\), extended by zero
off the centralizer roots. On a chamber \(P\), `primitiveFamily` is
\[
 c_P(i\Lambda)=\prod_{\delta>_P0}
 \exp\left(\tfrac i2\log|p|_F\,\Lambda
   \left(\sum_{\beta\ {\rm indivisible},\,\beta|_a=\delta}
     \operatorname{pr}_a(r(p\beta)+r(p^2\beta))\right)\right).
\]
Here \(\delta\) runs over distinct positive restrictions and
\(|\varpi|_F=q^{-1}\). Write \(r_x(t)\) for Arthur's original family
at a point \(x\). Write \(a_K\) for the operation `leviCorrection`
of taking the chamber sum for \(K\) at zero. `primitiveDefect` is
\[
 e_x(t,f)=\sum_K
    \big(a_K(c\,r_x(t))-a_K(r_x(t))\big)\,J_K(x,t,f).
\]
The perturbed integrals keep the same orbit quotient measure,
square root discriminant and character. The product precedes the
evaluation at zero.

## From points to the Haar lines

The setting is untwisted and uses the stable inputs at the unit
system \(B=1\). Assume a presentation by orbital generators,
the measured realization of the MW noninvariant row, a restricted
root realization for each centralizer and convergence of the original
Arthur sums to the comparison row on those generators. The formula
for \(e_x\) then equals `residualSum` for all parameters and tends
off the walls at one to the difference of the two point values.

Suppose the comparison maps satisfy Arthur's two equations and
that the proper Levi terms and the transferred lower stable terms
match on the prescribed support space \(H\). The measured stable
integrals agree there precisely when every finite presentation
\(\delta=\sum_x u_x\,\delta_x\) of a stable input in \(H\) satisfies
\[
    \sum_x u_x\lim_{t\to1}e_x(t,f)=0
\]
for every test \(f\). Each point uses its own approach filter.
A sufficient condition is that each such input has a carrying
set on whose closure no indivisible centralizer root with nonzero
restriction has a \(p\)-fold multiple. The criterion permits
cancellation between different points. It does not assume agreement
of the two top stable rows.
