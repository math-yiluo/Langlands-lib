# The two changes of variables in VII.7.8

`DescentRowsStatement` gives the transfer sum calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.8, pp. 896–899. This is a conditional statement about the matching
rows of `Endoscopy.SimultaneousTransfer`.

Use orbital test systems $A,C$ for the simply connected covers at $y$ and
at the base point, respectively, and a common stable system $B$. The maps
$T,T_0$ on the orbital quotients must satisfy the matching rows $M,N$.
Assume that the regular rows of $N$ determine stable classes and are
regular for $M$ as well. For a regular $x$ take $X(x)$ to be the support
of the finitely supported row $N_x$. Thus only nonzero coefficients are
indexed, and an empty matching set is allowed.

`DescentRows.back` is a bijection $b_x$ from $X(x)$ to the support of $M_x$,
representing the inverse of transport by $y$. The pulled back coefficient
$\Delta'(t)=M_x(b_x t)$ and orbital term $J(t)=I_A(b_x t,f)$ are `factor`
and `integral`. The permutation $a_x$ of $X(x)$ represents conjugation by
$i_{V,\mathrm{ad}}$. Given tests $f,f_0$, write $i,g$ for the two character
values $\omega_{\bar H}(i_{V,\mathrm{ad}}),\omega(g_V)$ and $c$ for the
change coming from outside $V$. The hypotheses `Laws` are
$$
 \Delta'(t)=cN_x(t),\qquad N_x(a_x t)=i^{-1}N_x(t),\qquad
 J(t)=g^{-1} I_C(a_x^{-1}t,f_0).
$$
These are the normalization rule of pp. 897–898, the covariance cited on
p. 899, and the orbital identity at the foot of p. 898. The geometric
realization of the bijections, the identities themselves, and the
computation of $c$ are separate inputs to this calculation.

The stable evaluation of $T[f]$ at $x$ is first expressed as the sum of
$\Delta'(t)J(t)$ over $X(x)$ as in (6), then as $c$ times the sum of
$N_x(t)J(t)$ as in (8). Replacing $t$ by $a_x t$ in that last sum gives
$i^{-1}g^{-1}$ times the base evaluation. Separation on the stable quotient
therefore gives $T[f]=c i^{-1}g^{-1} T_0[f_0]$.
