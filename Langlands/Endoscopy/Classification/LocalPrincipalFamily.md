# Recovering a Levi row along a central family

`PrincipalCuts.CentralFamilyStatement` gives a criterion for producing a
row of the enlarged Levi locus of `LocalPrincipalShifts` from ambient data.
This is useful when regularity in the ambient group can be lost on
removing a deep central power. The two Levi groups are second countable
and their Haar measures are right invariant.

Let $z,w$ be continuous homomorphisms from $F^\times$ to the two Levi
centers and $\chi$ a locally constant character into $\mathbb C^\times$.
Fix $t\in F^\times$. `Row.CentralFamily` requires an adapted ambient row
$S$ in the given set at $t$. Near $1$, outside the zeros of one nonzero
polynomial over $F$, there must be adapted rows $T_a$ in the same set with
the following comparison to $S$.

* `Row.Along` gives bijections on the two lists of representatives. They
  multiply the Levi coordinates by $z(a/t)$ and $w(a/t)$, respectively.
  The new source factors are $\chi(a/t)$ times the old ones.
* On each side `Descent.Along` requires a common positive volume for the
  intersection of the two centralizers with a compact set in the ambient
  group. It requires equality of the two quotients $d/(rJ)$, by cross
  multiplication, for every choice of chart Jacobians. Here $d$ is the
  ambient discriminant multiplier, $r$ the half modulus and $J$ the
  unipotent Jacobian at the corresponding Levi point.

The conclusion gives a Levi row $R$ in the enlargement of the set of
restrictions of the ambient rows. It gives a row $U$ restricting from
$S$ and related to $R$ by `Row.Translate` at $(z(t),w(t),\chi(t))$.
Thus $U$ has the centrally translated points, identical measured orbit
data in Levi coordinates and source weights multiplied by $\chi(t)$.
The polynomial may vanish at $1$.

The construction is to take $U$ by `MeasuredRowsStatement` and remove
the central multipliers and the factor $\chi(t)$. For the enlargement
condition, choose $a$ sufficiently near $1$ that both shifts belong to
the prescribed open subgroups and $\chi(a)=1$. Avoid the finitely many
roots of the polynomial using nondiscreteness of the local field. Restrict
$T_a$ by the same measured construction. Central translation preserves
the Levi centralizer. The two ambient centralizers are its image, so the
positive compact volume determines the common Haar measure. Uniqueness
of the compatible quotient measure gives the same orbit measure on the
Levi. The ratio hypothesis identifies the discriminant multipliers.
The resulting restriction of $T_a$ is a small shift of $R$ with equal
absolute factors since $\chi(a/t)\chi(t)=1$.

The motivation is Xu, arXiv:1504.08364, Appendix C, in particular the
formulas for the discriminants and the character of corresponding central
translations. The polynomial condition is an internal way to allow a
finite exceptional set on a one-parameter family. The statement assumes
the ambient variation, including its factor law. It does not assert that
such a family exists for a specified endoscopic datum.
