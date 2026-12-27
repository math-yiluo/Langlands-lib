# Realizing a distribution on a finite product

The identification preceding the theorem of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.6,
p. 699, views the unipotent coefficient transported by the exponential
as a tensor of local stable distributions supported on nilpotent cones.
`NonstandardRealizationStatement` isolates the algebraic requirement
for this step on products of tests.

Let $V$ be finite and $M_v$ a subspace of the dual of the test quotient
$q_v:T_v\to Q_v$. For a multilinear form $H$ on the $T_v$ the following
are equivalent.

* There are finite-dimensional $W_v\subseteq M_v$ such that $H(f)=H(g)$
  whenever $d(q_v f_v)=d(q_v g_v)$ for every $v$ and every $d\in W_v$.
* There is a unique $x\in\bigotimes_v M_v$ whose evaluation on every
  family $f$ equals $H(f)$.

The first condition is `FiniteEvaluations`. It concerns only values of
the form. In particular it can be checked on a finite list of local
orbital distributions by taking their spans. The equivalence is derived
by finite-dimensional interpolation and multilinearity. It does not
assert finiteness for an arbitrary stable distribution.
