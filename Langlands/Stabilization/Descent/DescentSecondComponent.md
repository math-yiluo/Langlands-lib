# The second component in the restricted product quotient

`DescentSecondComponentStatement` concerns \(u_2\) in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.6, pp. 881, 883 and 885–886, and the calculation at the end of
VII.7.7, p. 894.

`DescentPlace` records a local central covering, the base change on
geometric points, a map from the complex of centres to a two-term
complex modelling the tori, and an integral subgroup of the latter's
degree-zero hypercohomology. `DescentAdelic` supplies the global
two-term complex and map, and the compatible localization maps on
torus hypercohomology. It assumes integrality of each global class at
almost all places. Here \(V\) indexes **all** places.
In these coordinates `DescentAdelic.Q₂` is the quotient
\[
 \left(\prod\nolimits_v' H^0(F_v;S_{\rm sc}\to S)\right)
   \big/ \operatorname{im} H^0(F;S_{\rm sc}\to S).
\]
The complexes, comparison maps and integral levels are inputs.

A `Choice` specifies the decompositions of a global element and the
local elements of VII.7.6. At each place it supplies their fixed
quotient \(g_v\) (local element inverse times global element), a central
pair for those decompositions, and centrality of the boundary of the
compact lift. Its images under the maps to the tori must be integral
almost everywhere. `value` collects these images in the restricted
product and `second` takes their class in \(Q_2\).

The statement has two conclusions.

* Two choices give the same second component if the first family of
  fixed quotients has the form \(g_v\pi(h_v)g\), with \(g_v\) the
  second family, \(h_v\) local rational simply connected points and
  \(g\) one global rational point. This includes a change of global
  representative and the extra simply connected factors on p. 894.
* `Choice.Product` imposes multiplication of the global boundaries,
  commutation of the indicated lifted boundaries with the other
  factors as in `DescentCentralProductStatement`, and the local lift
  rules \(w''=ww'\), \(i''=ii'\), \(k''=k'k\). Under these conditions
  \(u_2u'_2=u''_2\).

This addresses the second component before identifying the changes
of all three components in \(Q_\infty\). It assumes the existence of
the indicated choices and the arithmetic properties of the input maps.
