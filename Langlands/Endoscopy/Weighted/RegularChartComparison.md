# Matching centralizer charts over two local fields

This is a consequence of the character action formula for a labelled
point. The tame coordinates and the mass of the positive subgroup come
from Waldspurger, *Endoscopie et changement de caractéristique*, §1.3
and §3.1.1(1), preprint pp. 7 and 29. The graded lists are based on
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §7.1, pp. 1809–1811.

Use local fields $F,L$ with residue fields identified with $k$. Equip
them with tame frames and gradings, and compatible quotients of the
absolute Galois groups through the same residue quotient. Assume a common
based datum with an action of the finite quotient, a stable Levi, and
Weyl group order invertible in $\bar k$. Take regular parameters $b,c$
with a common stable graded orbit $z$ in the two `HasLabel` relations.
For **any** geometric representatives of these parameters, let $e,d$
be character charts of affine tori satisfying `ToralChart`.

`TameOperator.RealizedBy` means restriction of an absolute Galois
element to a realization of the specified tame operator. Relate two
absolute elements when they realize a common operator. Under
`TameOperatorStatement`, `TameEquivarianceStatement` and
`ToralAlgorithmStatement` for each field, `RegularChartComparisonStatement`
asserts the following.

* The relation projects onto both absolute groups and preserves membership
  in inertia in both directions.
* There is one Levi Weyl element $w$ such that **all** related pairs
  have identical integral character actions in charts $e$ and $d\circ w$.
* The reduction mass in each original chart is `labelOrbitMass z.val`.
  Consequently any two reduction Haar measures give equal mass to their
  respective positive subgroups.

The result compares actions and subgroup volumes on the given graph.
It assumes the two labelling relations and charts and makes no identification
of the rational points of the two tori.
