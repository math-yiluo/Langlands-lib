# The twist coefficient in the range of Waldspurger's (H1)

`TwistRootStatement` concerns a `SimultaneousTransfer.NormData α θ` over a
nonarchimedean local field $F$ of characteristic zero. It assumes
`FiniteGeometricOuterOrder α` and `Weighted.WaldspurgerGroupBound F G`.
The latter is the numerical hypothesis of Waldspurger, *L'endoscopie tordue
n'est pas si tordue*, §4.4 (H1), p. 48. It includes the ramification index
$e_F$. In particular, for the absolute rank $r$ the bound requires
$m e_F+1<p$ for every positive $m$ with $\varphi(m)\le r$, where $p$ is
the residue characteristic. Only the numerical bound is used from the
weighted framework in the statement.

The automorphism $a$ here is `N.chart.a.torusIso` on the geometric pinned
source torus. The first two conclusions say that $a$ has finite order
prime to $p$. This is the torus action in the prime-to-$p$ observation
following (H1). The last two conclusions are

$$
 |\mathtt{N.det}|_F=1,\qquad \mathtt{N.twistRoot}=1.
$$

The coefficient comes from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.4, p. 35. In the norm chart `N.det` descends
the determinant of $1-da$ on the torus Lie algebra modulo its fixed space,
and `N.twistRoot` is the nonnegative square root of its residue-normalized
absolute value, viewed in $\mathbb C$.

The determinant assertion is a consequence of the order assertion. Each
eigenvalue of the displacement on that quotient is $1-\zeta$ with $\zeta$
a root of unity of order prime to $p$. The determinant is nonzero by the
norm data, so $\zeta\ne 1$. For $m$ the order of $a$, each $1-\zeta$
divides $m$ in the integral closure of the valuation ring, hence is a unit.
This calculation leaves the discriminant factors and the rational
component index in the transfer equation unchanged.
