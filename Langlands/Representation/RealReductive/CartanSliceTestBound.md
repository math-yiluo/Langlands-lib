# Two-sided tests near a translated Cartan slice

For a Cartan subalgebra $\mathfrak t$, a set $W\subseteq\mathfrak t$ and
$g\in G$, `cartanSliceSaturation` is the union of the conjugacy classes of
$g\exp t$ for $t\in W$. This set connects estimates for class functions on
a Cartan slice to estimates on a two-sided neighborhood of $g$.

Suppose $W$ is a neighborhood of zero and fix a sorted weight basis and
$\delta>0$. Consider all $g$ fixing $\mathfrak t$ under the adjoint action
pointwise and satisfying $|1-z_i|\ge\delta(1+|z_i|)$ for the eigenvalues
at all negative weight indices. `exists_nhds_mul_mem_cartanSliceSaturation`
gives a single identity neighborhood $U$ such that $UgU$ lies in this
saturation for each such $g$. Indeed, `exists_nhds_conj_cartanSlice` gives
an identity neighborhood $V$ for which $gV$ lies in the saturation. Take
$U$ with $UU\subseteq V$. For $y,z\in U$, write $g(zy)=k(g\exp t)k^{-1}$
with $t\in W$. Then $ygz=(yk)(g\exp t)(yk)^{-1}$.

`exists_cartanSlice_testBound` assumes that $\Theta$ is conjugation invariant
at regular elements and that for each identity neighborhood $U$ there is a
constant $C\ge 0$ with the following property. For every $g$ and every
complex $c$ of modulus at most one, a real lower bound $b$ for
$\operatorname{Re}(c\Theta)$ on $UgU$ satisfies $b\le \varphi(g)C$.
The theorem gives the same estimate, with a uniform constant for the
specified $W$, basis and separation, when $g$ satisfies the conditions above
and $g\exp W$ consists of regular elements on which the lower bound holds.
Conjugation invariance transfers the lower bound to the saturation, hence
to the two-sided neighborhood just constructed. Applying the assumed test
estimate to that neighborhood finishes the proof.
