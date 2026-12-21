# Finite descent through chamber sums

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.3(1)–(2), printed pp. 938–940 (PDF pp. 378–380), and
VIII.1.4(1)–(4), pp. 941–943 (PDF pp. 381–383), move the contour for a
Levi summand and collect the weights for chambers with the same
intersection. The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## The value for sufficiently deep shifts

In a finite arrangement $R$ closed under negation, choose a direction
$w_P$ for each chamber as in `Direction`. Take a full lattice,
probability Haar measure $\sigma$ on its imaginary torus, and a partition
by chamber weights $\omega$. Write $C_R(\varphi)$ for `chamberLimit`,
the limit of `chamberSum` with shifts $t w_P$ as $t$ tends to $+\infty$.

The first part of `ChamberDescentStatement` says that if the denominator
of $\varphi$ can be cleared at one height by a list of coroot factors
then the value is eventually constant. It equals the sum for any
family of shifts satisfying `DeepShift` relative to those directions
and that list. This explains the use of a total limit operator in the
definition. No characterization of its value for general divergent
families is asserted.

## Restriction of the arrangement

Let $S_i\subseteq R$ be a finite family of subarrangements closed under
negation, with their own choices of directions. For each $i$, let
$\psi_i$ have a clearing list of factors on the coroot rays of $S_i$.
Suppose

$$
\varphi(z,1)=\sum_i d_i\psi_i(z,1)
$$

whenever none of the denominators of this family vanish at $z$.
The second part of the statement gives

$$
C_R(\varphi)=\sum_i d_i C_{S_i}(\psi_i),
$$

where $C_{S_i}$ uses `restrictWeights` for the given inclusion. This
is the sum of the original chamber weights over each fibre of
$P\mapsto P\cap S_i$. The same arrangement may occur several times.
In particular the identity applies to finite linear combinations on
one arrangement.

The hypotheses separate the analytic argument from the weighted
character identities that supply $\varphi$, $\psi_i$ and $d_i$ in the
two applications. The statement does not prove the character identities
or their interpretation as identities of invariant test functions.
