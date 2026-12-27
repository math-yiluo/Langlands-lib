# The kernel of the orbital values in one target component

`UnipotentComponentKernelStatement` is a componentwise criterion for
unipotent induction. It is derived from semisimple support and the
coordinates of measured orbital integrals in the setting of Arthur,
*A stable trace formula I. General expansions*, §1 (1.4), (1.7) and
§2, pp. 30–34.

Let $P$ be a finite target unipotent series, $Q$ a Levi unipotent series
and $I$ a Levi induction satisfying `SemisimpleSupport`. Fix a label $y$
of $Q$ with orbital basis index $\mu$ and measure ratio $r_y$. Consider
the prescribed row
$$
  L(f)=r_y\sum_p (I.\mathrm{ind}\Gamma(\mu,p))(f).
$$
The sum is over semisimple parts. Let $j$ be the target component index
of $y$, and $J$ the classes of rational unipotents on $j$ modulo conjugacy
over the given set of places. Each $d\in J$ has a label $\ell(d)$ in
$P$ by `componentLabel`. Write $e_d$ for the orbital basis index of this
label and $r_{\ell(d)}$ for its series ratio. Use the pure representatives
with transported measures given by `componentRatios` to form the orbital
values $O_d$. The entry of `I.seriesMatrix P Q` in this column is
$$
  a_d=r_y\, I.\mathrm{res}\Gamma(e_d,\mu)/r_{\ell(d)}.
$$

The row $L$ vanishes on the common kernel of the $O_d$ exactly when the
following support condition holds. Every unipotent basis index $e$ outside
$\{e_d:d\in J\}$ has $I.\mathrm{res}\Gamma(e,\mu)=0$. This condition
excludes indices on other components as well as unipotent indices missing
from the rational labels on $j$.

For arbitrary complex $c_d$, the equality $L=\sum_d c_d O_d$ holds
exactly when the support condition holds and $c_d=a_d$ for every $d$.
If tests $t_d$ with $O_e(t_d)=\delta_{ed}$ are supplied, vanishing on the
common kernel together with $L(t_d)=c_d$ is equivalent to those same
coordinate conditions. If support fails, some ambient test has all
$O_d(f)=0$ but $L(f)=1$.
