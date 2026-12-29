# Compact averages on real twisted orbits

`RealCompactAverageStatement` isolates the compact averaging argument
in the formula of R. Rao as used by Arthur, *The local behaviour of
weighted orbital integrals*, pp. 246–247, and in the invariant measure
argument on pp. 255–256. The orbital denominator and character are those
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue I*,
II.1.2, pp. 185–186.

Write $A=M(\mathbb R)$ for the real points of an affine real group of
finite type with automorphism $\tau$, and $T_x(y)=x^{-1}y\tau(x)$.
Fix a two-sided Haar measure on $A$. Let $i:P\to A$ be a closed embedding
of a second countable locally compact Hausdorff group with its Borel
structure, and let $K$ be a compact subgroup with $A=i(P)K$.
For a measure $\sigma$ on $A$ finite on compacts assume
$$
(T_{i(q)})_*\sigma=\Delta_P(q)\sigma ,
$$
where $\Delta_P(q)$ is the factor by which right translation by $q$
pushes forward left Haar measure. Push $dk\,d\sigma(y)$ forward by
$(k,y)\mapsto T_k(y)$ for any Haar measure $dk$ on $K$. The result
$\nu$ is regular and twisted invariant. On each orbit $S$ its mass is
$dk(K)\sigma(S)$.

Suppose $\sigma(S)>0$ for the orbit of $p$. Use a smooth affine model
of the twisted centralizer and the subgroup $H$ of real points of its
algebraic identity component. For every compatible quotient measure on
$H\backslash A$, its image $\rho$ by $Hx\mapsto T_x(p)$ is finite on
compact sets and equals a positive finite multiple of $\nu|_S$.
For a continuous unitary character $w$ and a continuous test $f$
supported in a compact set $L$ with $|f|\le b$, the descended integrand
$w(x)f(T_x(p))$ is integrable with integral of its absolute value at
most $b\,\rho(L)$. The integrand is defined to be zero if $w$ is
nontrivial on $H$.

This gives a criterion for absolute convergence before multiplication
by the discriminant. The construction of the measure on a particular
slice and verification of its covariance are separate inputs.
