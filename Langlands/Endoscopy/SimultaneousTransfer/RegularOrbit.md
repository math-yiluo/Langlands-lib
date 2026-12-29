# Joint properness of twisted orbits on a regular slice

The orbital integrals in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, use the neutral
centralizer quotient. To control the support of the tests in families
of regular matching rows for I.4.11(i), pp. 95–96, one also needs a
uniform estimate on the full quotient. This module derives such a
properness result from `RegularCompact` and `SemisimpleOrbitProper`.

Let \(p_t\) be a family of regular points for a twist \(\alpha\), and
let a subgroup \(H\) of \(G(F)\) be contained in every twisted
centralizer of \(p_t\). The map `familyOrbit` is
\[
T\times H\backslash G(F)\longrightarrow T\times G(F),\qquad
(t,Hx)\longmapsto (t,x^{-1}p_t\alpha(x)).
\]
Here \(G\) is affine and locally of finite type over a nonarchimedean
local field \(F\). The map is continuous when \(t\mapsto p_t\) is
continuous, by descent along the product of the identity and the open
quotient map.

`isProperMap_familyOrbit` takes a `Source` for \(\alpha\), so in
particular \(G\) is connected reductive and the twist has finite
geometric outer order. Suppose \(F\) has characteristic zero,
\(t\mapsto p_t\) is continuous, \(H\) contains the rational points of
the neutral centralizer at every parameter and for each \(t\),
\(p_s p_t^{-1}\in H\) for all \(s\) sufficiently close to \(t\).
Then `familyOrbit` is proper. There is no restriction on the topology of
\(T\). In particular one may take a constant full twisted centralizer
for \(H\) under the stated local difference condition.

To see the uniform bound, fix \(t\) and a compact set \(C\) of orbital
values. By `compact_regular`, if \(s\) is sufficiently close to \(t\)
and \(x^{-1}p_s\alpha(x)\in C\), then \(x^{-1}p_t\alpha(x)\) lies in a
fixed compact set. Its preimage under the orbit map for the neutral
centralizer at \(t\) is compact by `semisimpleOrbitProper`. Projecting
this preimage continuously to the \(H\)-quotient gives a compact set
containing all such \(Hx\).

Finally, suppose the images of an ultrafilter converge to \((t,y)\).
The parameters converge to \(t\) and the orbital values eventually lie
in a compact neighborhood of \(y\). The bound just proved puts the coset
ultrafilter eventually in a compact set, so it converges to a coset
\(q\). Continuity and uniqueness of the limit in \(G(F)\) give
`familyOrbit` at \((t,q)\) equal to \((t,y)\), as required by the
ultrafilter criterion for properness.
