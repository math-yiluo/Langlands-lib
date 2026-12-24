# Restriction of rational labels and measured tensor rows

The comparison uses rational unipotent classes as in J. Arthur, *A
measure on the unipotent variety*, Theorem 8.1 and p. 1273, and the
product of orbital integrals at the old and added places in *A stable
trace formula I. General expansions*, §2, pp. 30–34.

`GlobalKGroup.rationalClassAt` records the global component and the
conjugacy class of the localization of a rational element. For finite
sets of places $V\subseteq S$, `UnipotentRestrictionStatement` gives
a unique surjection on rationally represented unipotent labels that
sends the class at $S$ of each rational unipotent element to its class
at $V$.

Now take an enlargement from $V$ to $S$ and hyperspecial levels outside
$V$. Suppose the measured lifts $P$ at $V$ and split lifts $Q$ at $S$
index the respective sets of rational labels bijectively via their
unipotent factors. Suppose the index set at $V$ is finite. There is a
surjection $\rho$ from the larger-level indices to the original ones
implementing restriction of factors. The original orbital class in the
splitting of $Q_y$ is the class of $P_{\rho(y)}$.

Write $I^P_x$, $I^Q_y$ for the measured integrals, $r_x$, $s_y$ for
their ratios to the respective basis distributions, and $\sigma_{k_y}$
for the orbital distribution of the added class of $Q_y$. For any test
$g$ at the added places,
$$
 I^Q_y(f\otimes g)=\sum_x a_x I^P_x(f)\quad\text{for all }f
$$
if and only if $a_x=0$ for $x\ne\rho(y)$ and
$a_{\rho(y)}=s_y\,\sigma_{k_y}(g)/r_{\rho(y)}$. This includes the case
where the added integral vanishes. The calculation concerns ordinary
orbital integrals on the same group at two sets of places.
