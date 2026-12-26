# The abelian group of global rigid classes

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.6 and Theorem 3.7.3 (p. 47), uses
$H^1(P\to\mathcal E,Z\to S)$ as an abelian group for a torus $S$.
The group law here works for any abelian group of coefficients with a
Galois action and a prescribed subgroup for the values on $P$.

`rigidMul` and `rigidInv` multiply and invert cocycles pointwise. The
cocycle equation follows from commutativity and the action by
automorphisms. Local constancy and the subgroup condition on $P$ are
preserved. If two cocycles are replaced by cohomologous cocycles using
$g$ and $h$, respectively, their product changes by the coboundary of
$gh$. Likewise inversion uses $g^{-1}$. Thus these operations descend to
classes. The group axioms follow on representatives, with the trivial
class as identity. The construction parallels the local one in
`Langlands.Endoscopy.Rigid.TateNakayama`.

`RigidH1.mapHom` and `localizationHom` preserve products and the identity
because the coefficient maps do. For a commuting square of group schemes,
`schemeMap` is the induced map on global rigid classes. The square ensures
that the map carries the prescribed image subgroup into the new one.
`schemeLocalization_map` proves that this change of coefficients commutes
with localization by extending points along the chosen embedding and using
naturality of base change. This last square also holds for noncommutative
groups, as an equality on pointed set elements.
