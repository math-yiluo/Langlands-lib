# Extracting coefficients with fixed central character

These elementary character lemmas support the spherical transform argument
in Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986),
§3. They apply to any finite sum of complex characters of the exponent lattice
$L=\mathbf Z^{m+1}$ with a prescribed value $a\in\mathbf C^\times$ at the
constant vector $\mathbf 1$.

`normalize` replaces $b$ by $p(b)=b-b_m\mathbf 1$, taking the last index to be
$m$. If $z$ is any lattice character, `withCenter` sends $b$ to
$a^{b_m}z(p(b))$. This gives the prescribed scalar value. Evaluations at
distinct lattice vectors are distinct complex characters of the parameter
group. Indeed, the character $b\mapsto 2^{b_i}$ distinguishes any two vectors
differing at $i$, as can be seen by taking norms.

Suppose $\sum_{i\in s} c_i\omega(b_i)=0$ for every $\omega$ with this scalar
value. Substitute `withCenter`, group the terms by $d=p(b_i)$, and apply
Dedekind's linear independence of characters to the resulting function of
$z$. The coefficient of evaluation at $d$ is then zero, giving
$\sum_{i\in s,\ p(b_i)=d}c_i a^{(b_i)_m}=0$ in `sum_fiber_eq_zero`.
