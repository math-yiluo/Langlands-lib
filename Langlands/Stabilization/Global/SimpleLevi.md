# Geometric criteria for the simple coordinate at a finite place

`SimpleLeviStatement` addresses the proper Levi step of the graded image
argument in Arthur, *The Endoscopic Classification of Representations*,
§2.1, Corollary 2.1.2, (2.1.11), pp. 61–62. For the simple unitary
embedding the image in question is that of Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5,
§3.1, Proposition 3.1.1(b), (3.1.9), p. 44. The relevant and irrelevant
restrictions follow the simultaneous transfer framework of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11(i) and I.4.12, pp. 95–97.

Let $Z$ be a `SimultaneousTransfer.LocalFamily` over a nonarchimedean local
field of characteristic zero. Fix the descent laws, a grading $A$, lower
transfer existence and an elliptic coordinate $e$. Assume the target
cuspidality criterion `A.TargetGeometry` and the following conditions
`SimpleGeometry` on the regular loci of the specified Levis. The relation
`B.Relates p q a` uses a symmetry $c$ of the stable space, pairing $p$
with $r$, and stable conjugacy of a central translate $zr$ with $q$.
The required multiplier is

$$ a = \chi(z)^{-1} \operatorname{weight}_c(p,r). $$

* At every common regular point for an irrelevant restriction, its ambient
  point is related to itself with multiplier different from one. This
  condition is empty in the absence of such restrictions.
* For two occurrences of the same lower pair, take any common regular
  point in the first. There is one in the second whose central translate
  is stably conjugate to the first point, and whose ambient point is
  related to the first ambient point by the same inverse character factor.
  `atPair` identifies the target groups via equality of pair labels.
* For every symmetry of a lower pair and every point in the common regular
  locus, a paired preimage also lies in that locus. Its ambient point is
  related to the given ambient point with the lower symmetry's multiplier.

Then `SimpleRestrictions` holds on the actual stable quotients of
`Z.diagram`. Restrictions of a fixed top class vanish at irrelevant
occurrences and agree at repeated occurrences. Each leading restriction
is cuspidal and fixed under its pair symmetries. The geometric hypotheses
are sufficient criteria. Establishing them for each group, in particular
the effect of the stabilizers in Arthur's discussion on p. 62, is separate
from this implication. The conclusion uses no spectral character identity.
