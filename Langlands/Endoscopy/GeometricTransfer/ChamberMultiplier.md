# A uniform estimate for shrinking cutoffs

`RayJet.Shrinking χ loss` describes complex-valued smooth cutoffs
$\chi_t$ for $t>0$. Each is one near the origin and zero outside the
closed ball of radius $t$. For each $i$ the $i$th derivative is uniformly
bounded by $B_i t^{-\ell(i)}$ for sufficiently small $t>0$, where
$\ell$ is `loss`.

For an extension $f$ smooth at zero, `Shrinking.small` proves uniform
convergence of $D^n(\chi_t f)$ to zero as $t$ decreases to zero if
the homogeneous terms of $f$ vanish through
$$
  \operatorname{cutoffOrder}(\ell,n)=
  \max_{0\le i\le n}\{n-i+\ell(i)\}.
$$
For the ordinary scale $\ell(i)=i$, `cutoffOrder_id` gives $n$.

On the ball of radius $t$, `FlatThrough.bound_ball` bounds the derivative
of order $n-i$ of $f$ by $M_i t^{\ell(i)+1}$. The $i$th summand in the
Leibniz bound is thus at most a constant times $t$. A finite sum gives
the required estimate. The product bound uses a fixed open ball on which
$f$ is $C^n$. Outside the shrinking ball the product vanishes locally.

This estimate supplies the analytic step for cutting off the smooth
chamber extensions in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.5.2, pp. 121–124. The compatibility of
cutoffs on different charts with the space of orbital integrals is a
separate issue.
