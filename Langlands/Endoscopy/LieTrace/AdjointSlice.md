# Adjoint slices and tangent shifts at a fixed level

These are two local inputs to `SliceAt` in `SliceDescent`. They isolate
the analytic part of the conjugation and enlargement of cosets in
Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), IV.3–IV.6, pp. 55–59. Both assertions are derived
from the differential of the adjoint action. They apply to arbitrary
points, including nonzero nilpotent directions.

Let $G$ be connected reductive over a nonarchimedean local field $F$
of characteristic zero and put $V=\mathfrak g(F)$. Write $M$ for a
compact open additive subgroup of $V$ and $\Gamma$ for any set of
continuous additive automorphisms containing the actions of all elements
of $G(F)$. A level symmetry is a member of $\Gamma$ carrying $M$ onto
itself. Fix $z\in V$ and write $D=\operatorname{ad}(z)$.

* `LevelSliceStatement` takes a complement $W$ to the range of $D$ and a
  neighborhood $U$ of zero in $V$. Each $y$ sufficiently close to $z$ can
  be moved by a level symmetry to $z+(W\cap U)$.
* `LevelShiftStatement` fixes $t$ in the range of $D$. There is a
  neighborhood $U$ of $z$ such that, for all sufficiently small $a\in F$
  and all $s\in U$, some level symmetry sends $s$ to $s+a(t+m)$ for
  some $m\in M$. The neighborhood and the bound on $a$ may depend on $t$
  and $M$. In particular one can take $a$ from a sequence tending to zero
  and intersect the neighborhoods for finitely many tangent vectors.

The reason for these formulations is the strict derivative of
$(s,v)\mapsto\operatorname{Ad}(\exp(v)^{-1})s$ at $(z,0)$, given by
$(u,v)\mapsto u+Dv$ in `WeylExpChart.hasStrictFDerivAt_orbit`. Restricting
the first variable to $z+W$ gives a surjective derivative. For the shift,
compare the values at $(s,av)$ and $(s,0)$ with $Dv=t$. Strict
differentiability makes the error lie in $aM$ uniformly for nearby $s$.
Compactness and openness of $M$ ensure that sufficiently small conjugations
preserve it in both directions.
