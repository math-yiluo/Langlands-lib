# Negative simple representatives for even orthogonal nilpotents

Let $F$ have characteristic zero and let $d\in F^\times$. In the Lie
algebra for $H^m\perp\langle 2,-2d\rangle$, take a nilpotent matrix $X$
such that $X^{2m}\ne 0$. `EvenPrincipalStatement` asserts that there is
a determinant-one isometry $g$ over $F$ for which $Y=g^{-1}Xg$ satisfies
`EvenNegative`. This means that, for every Galois extension $K/F$ in the
chosen universe and every $r\in K$ with $r^2=d$, one has
$$
 C_r Y_K C_r^{-1}=\sum_{i\in\mathrm{Simple}(m)} t_i X_{-i},
 \qquad t_i\in K^\times.
$$
Here $C_r$ is `EvenOrthogonal.changeBasis m r` and $X_{-i}$ is
`EvenOrthogonal.negativeSimple K i`. The same $g$ works for both choices
of square root. In dimension two the index set is empty.

This is a linear algebra step in the regular nilpotent orbit calculation
for AGIKMS D.1.2 and D.3. It links the long string criterion in
`EvenRegularRankStatement` to the simple root coordinates used for the
Whittaker character.
