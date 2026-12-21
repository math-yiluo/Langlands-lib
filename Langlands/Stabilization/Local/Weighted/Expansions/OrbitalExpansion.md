# From the corrected estimates to the orbital tensor formula

`OrbitalExpansionStatement` isolates the analytic and linear step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.2(ii), printed p. 280, using (3)–(5) on pp. 281–282. Fix the measures
and a basis $B_i$ of the geometric distribution space $D$ at the filter $p$.
For the orbital application one uses the semisimple class filter and the
normalized orbital basis. The functionals $w_L$ act on the quotients of
$D$ by the kernels of induction, computed from the ordinary restrictions
$r_L$. Write $[\gamma]_L$ for the quotient image.

For each $i$ take the correction family $c_i(t)$ with vector
$q_i(\alpha)\alpha$ and perturbation given by the integral characters
$\chi(\alpha)$. The coordinates $X$ recover each nonzero restricted root
from its character. Let $R_K$ consist of the roots vanishing on $K$.
For linear families of functions $f_K$, suppose the row estimates of the
form used on p. 281 hold for each $i,L$,

$$
w_L([B_i]_L)\sim \sum_{K\in\mathcal L(L)}
    (\operatorname{Ind}_{a}^{L} c_i(t))_{L}^{K}(0) f_K(B_i)(t).
$$

Here induction and evaluation in a summand are inside $R_K$. The relation
is `Equivalent S d`, with all the characters in the finite set $S$.
Then for every $\gamma\in D$ there is a representative $g$ with
$f_a(\gamma)\sim g$ whose germ at one is

$$
\sum_{L\in\mathcal L(a)}\sum_{J\in\mathcal J_L}
   (1\otimes w_L)\,\operatorname{inverseRhoJ}^{L}_{J}(\gamma).
$$

The classes use the nonzero restricted roots of $R_L$ in the chosen
coordinates and rank $n_L=\dim a-\dim L$. Each basis weight is the signed
covolume in `CoordinateExpansion` divided by $2^{n_L}$ for a sum over
both signs. The map `inverseRhoJ` includes the factor $(-1)^{n_L}$ of
(3), absent from the displayed definition (5). Germs identify functions
up to local almost everywhere equality. This implication does not establish
the row estimates for weighted integrals or construct those integrals.
