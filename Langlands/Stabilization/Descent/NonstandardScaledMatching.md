# Matching Lie tests after a change of scalar

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.5.7, p. 700, compare the maps on stable orbital integrals attached to
$j_*$ and $qj_*$. The measure and discriminant factors in their calculation
cancel over a set of places. `NonstandardScaledMatchingStatement` isolates the
calculation at one place before this cancellation.

Let $v$ be a place of a number field $F$. Take local pins $A,B$ and
nonstandard triples $T,T'$ on them related by `Scaled T T' q`, where
$q\in\mathbf Q^\times$. This uses fixed chambers and the same root bijection.
Fix ambient measures on both groups. `RegularDimensions B k d` asks that
each point of a regular toral stable class on the second side have Lie
centralizer dimension $k$ and quotient dimension $d$.

There is a complex linear automorphism $e$ of the test space on the second
Lie algebra with $(eg)(Y)=g(q^{-1}Y)$. For every pair $f,g$, matching for
$T$ is equivalent to matching for $T'$ of
$$
  \bigl(c_v f,eg\bigr),\qquad
  c_v=\sqrt{|q^d|_v}\,|q|_v^k.
$$
Here `rowFactor` uses the local modulus normalized for the product formula.
The inverse of $|q|_v^k$ multiplies the additive centralizer measure under
pushforward, so the quotient integral acquires the factor $|q|_v^k$.
Matching tests all compatible measured rows in `Local.Matches`. The result
does not assume the existence of transfers or assert invariance of a global
coefficient.
