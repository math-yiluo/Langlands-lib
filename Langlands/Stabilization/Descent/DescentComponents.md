# The rational image in the fixed component group

`DescentComponentsStatement` gives the quotient and cardinality in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.4(5)–(6), p. 921. Work at a fixed rational representative, with
geometric centralizer $Z$ and descent subgroup $I$ inside $G$. The
inclusion of $I$ is `D.j`. `DescentComponents` supplies the inclusion of
$Z$ and an equivariant surjection $\pi:Z\to Q$ onto a finite group with
kernel the inverse image of $I$. Thus $Q$ plays the role of $\Xi[d]$.

Write $Y$ for the elements whose boundaries $y\sigma(y)^{-1}$ lie in $I$.
The set `fibre` consists of the double classes of $(Z\cap Y)G^\Gamma$
modulo $I$ on the left and $G^\Gamma$ on the right. The first conclusion is
$z\in Z\cap Y$ exactly when $\pi(z)$ is fixed. The second constructs a
bijection

$$
Q^\Gamma / \pi(Z^\Gamma) \longrightarrow
 I\backslash (Z\cap Y) G^\Gamma/G^\Gamma
$$

sending a fixed component to the double class of any lift. This is a
quotient of sets of cosets. No normality of the rational image in the
fixed group is assumed. Its order is the rational index
$[Z^\Gamma:Z^\Gamma\cap I]$. Hence the size of the double class set times
that index is $|Q^\Gamma|$.

The statement addresses the double class description (5). Identifying it
with the fibre of the rational conjugacy map at a given representative
and computing the fixed group by Weyl transport in (7) are separate steps.
