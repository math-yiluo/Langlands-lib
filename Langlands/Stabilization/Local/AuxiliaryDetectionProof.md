# Inversion and small-support tests

`auxiliaryDetection` proves both parts of
[`AuxiliaryDetectionStatement`](AuxiliaryDetection.md) for the
[auxiliary sum](AuxiliarySum.md) in Mœglin–Waldspurger X.3.5 (1), vol. 2,
p. 1164. The field is nonarchimedean of characteristic zero.

## Inverting the elliptic coordinates

Choose the simultaneous transfer $T$ of I.4.11(i), vol. 1, pp. 95–96,
from `NonarchimedeanStatement`. For a representative test of an orbital
class $x$, its matching equation and `Factors.row_apply` give

$$
  \operatorname{ev}_p(T_e x)=d(\theta^*)^{1/2} B_{e,p}(x).
$$

Here $B$ denotes the auxiliary sum, with the inverse component index
multiplying the neutral orbital integral. The factor $d(\theta^*)^{1/2}$
in I.4.9 (4), pp. 91–92, is external to $B$. Thus equality of auxiliary
sums gives equality of evaluations of each transferred coordinate.
`LocalMatching.determines` uses the given `DescentLaws` to show that
the selected rows determine stable classes.
`Matching.Determines.eq_of_eval_eq` upgrades this to equality of stable
classes, and injectivity of $T$ gives equality in the source quotient.
The converse follows by evaluating equal classes. Under the hypothesis
$B_{e,p}(x)=s(e,p)B_{e,p}(y)$, comparison with the zero class shows that
$x=0$ exactly when $B_{e,p}(y)=0$ on all rows where $s(e,p)\ne 0$.
Taking $s$ identically zero gives the inversion step on p. 1165.

## Prescribing the constant-term value

Fix one row $p$ and write $a_j$ for the ambient images of its rational
representatives, assumed strongly regular in the ambient group.
The lemma `isolate` removes from
$U$ the union of the orbits of $a_j$ for $j\ne i$. This is a finite union
of closed sets by `semisimpleOrbitProper`. The isolation assumption ensures
that $a_i$ remains in the resulting open set. Apply `orbitalInterpolation`
to the singleton $\{a_i\}$ in this set, using triviality of the character
on the full rational stabilizer of $a_i$ and `Source.discriminant_ne_zero`.
This realizes any normalized integral $b$ at $a_i$. For each other
representative the weighted orbital integrand vanishes because the support
misses its orbit.

`SourceLevi.eval` identifies all these integrals with the normalized Levi
orbital integrals of the constant term. Only the summand at $i$ remains.
Its coefficient $c_i$ is nonzero because the transfer factor at a match
is a unit and `GeometricIndices.centralizerCount_pos` gives positivity of
the rational index. Taking $b=z/c_i$ gives the requested value $z$.
In particular $z=1$ gives the local normalization used in X.7.7, p. 1238,
under the stated geometric hypotheses. The additional cuspidality,
vanishing and character conditions in that passage lie outside this
single-row assertion.

## Sources

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue* (2016), with the sections and pages cited above.

* Volume 1, `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Volume 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, PDF SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
