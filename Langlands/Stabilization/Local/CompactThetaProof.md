# Cancellation in the compact theta recursion

`CompactSystem.compactThetaStatement` proves
`CompactSystem.CompactThetaStatement`. The argument follows the proof of the
Proposition in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.5, printed p. 946 (PDF p. 386),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`. There the
equivariance of ${}^c\theta^{\tilde G}_{\tilde M}$ is obtained by applying the
conjugation law 1.4(2) to the recursion VIII.1.5(1) and cancelling the terms
of the proper parabolics by the recursion for smaller Levis. Here the same
cancellation is combined with well-founded induction on the finite Levi order.

Write $\theta_L$ for the entry of a row at $L$, ${}^c\phi^G_L$ for `C.cφ L G`
and $[f]$ for the orbital class `classOf f`.

## Recursion, expansion and uniqueness

`sum_diagonal` splits the full sum $\sum_L\theta_L({}^c\phi^G_L f)$ into the
term $L=G$, which is $\theta_G([f])$ by `CompactSystem.diag`, and the terms
$L<G$. The terms with $L\not\le G$ vanish by `CompactSystem.off`. Hence the
recursion and the full expansion are equivalent (`recursion_iff`).

`unique_row` proves that two solutions of the recursion agree, by
well-founded induction on $G$. Every orbital class has the form $[f]$, and the
right side of the recursion at $G$ involves only the entries at $L<G$, which
agree by the induction hypothesis.

## Existence and equivariance

The private map `residual` is
$$
R_G(f)=\phi_G(f)-\sum_{L<G}\theta_L({}^c\phi^G_L f)
$$
for a row $\theta$. The row `compactTheta` is defined by well-founded
recursion on the chosen linear representatives `representative`, and the
unfolding equation `WellFounded.fix_eq` gives `theta_eq`: its entry at $G$
is $R_G$ applied to the representative of the class.

`cancel_proper` shows that $R_G(\delta_{G,y}f)=0$ when the expansion holds at
every $K<G$. By `Conjugation`, $\phi_G(\delta_{G,y}f)$ is the sum over
$K<G$ of $\phi_K(q_{G,y,K}f)$, and for $L<G$ the compact term
${}^c\phi^G_L(\delta_{G,y}f)$ is the sum over $K<G$ of
${}^c\phi^K_L(q_{G,y,K}f)$. After interchanging the two finite sums, the
inner sum at $K$ runs over $L<G$. The entries with $L\not\le K$ vanish, and
$L\le K<G$ implies $L<G$, so the inner sum is the full expansion at $K$
evaluated on $q_{G,y,K}f$. By hypothesis it equals $\phi_K(q_{G,y,K}f)$,
which cancels the corresponding term of $\phi_G(\delta_{G,y}f)$.

`expansion_theta` proves the expansion for `compactTheta` by well-founded
induction. At $G$, the induction hypothesis and `cancel_proper` show that
$R_G$ vanishes on each image of $\delta_{G,y}$. By `Density` the kernel of
the orbital projection lies in the span of these images, so $R_G$ factors
through the orbital quotient (`Submodule.liftQ`). Since the chosen
representative of $[f]$ has class $[f]$, the value of $R_G$ on it equals
$R_G(f)$. With `theta_eq` and `sum_diagonal` this gives
$\sum_L\theta_L({}^c\phi^G_L f)=R_G(f)+\sum_{L<G}\theta_L({}^c\phi^G_L f)
=\phi_G(f)$.

The main theorem collects the three parts. The recursion for `compactTheta`
follows from the expansion by `recursion_iff`. For equivariance, the
recursion rewrites $\theta_G([\delta_{G,y}f])$ as $R_G(\delta_{G,y}f)$,
which vanishes by `cancel_proper` applied to the expansion just proved.
