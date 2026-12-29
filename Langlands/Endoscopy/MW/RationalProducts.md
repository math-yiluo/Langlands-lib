# Rational products in the chart of a triplet

`Langlands.Endoscopy.MW.RationalProductsStatement` combines the dual
construction and rational realization in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.2–3,
pp. 58–62, especially I.3.3 (1) and (3).

Let $F$ have characteristic zero. Assume the continuous Weil projection
has dense range and `FiniteWeilDescent`. Given a triplet, one closed
matrix chart with reductive dual works for all dominant characters $x$
of its pinned torus fixed by the Weil action and the inverse based twist.
View $x$ as a cocharacter $i$ of the dual group. Its commutant in the
matrix L-group is a closed twisted Levi containing the Weil section.
Its dual is reductive and is the commutant in the ambient dual of the
identity component of the joint fixed center.

For a representative $a$ of the triplet class, the matrix image of $a$
is a cocycle for this Levi. A second central cocycle represents the same
triplet class exactly when its matrix image is cohomologous to this one
in the Levi.

Fix a Levi datum $D$ for this cocycle. `ProductAt D c E` means that $E$
has parameter $c\widetilde\zeta$, where $\widetilde\zeta$ is the original
parameter of $D$, has exactly the prescribed matrix cocycle, and has
group the product of the connected dual centralizer of its parameter
with the group of $D$.

`RationalProducts` gives a single $z\in Z(\widehat M)$ for which the
following conclusions hold.

* For $v\in Z(\widehat M)$ a product at $vz$ exists exactly when $v$ is
  Weil-fixed. This exact criterion uses the specified cocycle representative.
* For every such product, the cocharacter lands in the smaller endoscopic
  dual. The smaller dual and the smaller extension are the full intersections
  with the original dual Levi and its extension, respectively.
  `RealizesLeviInclusion` realizes the two extensions on a quasi-split
  group over $F$ and a rational Levi, with compatible pinned models and
  defining dual cocharacter $i$.
* Starting at any Weil-fixed translate $wz$, the elliptic classes of
  joint Weil- and twist-fixed translations modulo the ambient center are
  finite. Here `ellipticClasses` tests the product subgroup and parameter,
  allowing the cocycle of the datum to vary within its class. If $D$ is
  elliptic there is an elliptic product at $vwz$ for a joint fixed $v$,
  with the prescribed cocycle itself.

The input to this construction is a dominant invariant face in the
pinned datum. The statement concerns the rational groups and their Levi
inclusion. It leaves the twisted spaces over these groups separate.
