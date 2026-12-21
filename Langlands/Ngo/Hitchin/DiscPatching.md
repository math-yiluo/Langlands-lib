# Patching a Hitchin fibre and its Picard groupoid

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §4.15,
pp. 84–85, uses modifications at the finitely many points outside a
regular semisimple open. The following gluing step works with any finite
set of closed points on a smooth separated curve over a perfect field.
Choose a coordinate at each point as in `FamilyDisc.Coordinate`. Let $R$
be a test algebra, $a$ a parameter on the curve family over $R$, and
$G$ and $J$ affine, flat and locally of finite presentation over the curve
and the characteristic space respectively. The two constructions can be
used independently.

* `HiggsPatches` uses the quotient groupoid for the $G$-space of field
  values with characteristic $a$. An object gives a pair on the complement,
  a pair on each disc and an isomorphism from the restriction of the first
  to the restriction of the second on each punctured disc.
  For affine invariant $χ$, `higgsDiscGluing` gives an equivalence from
  `HiggsFiber` to this category.
* `PicardPatches` uses the same diagram for torsors under $J_a$.
  `picardDiscGluing` gives an equivalence from `Picard` to these data.

The proof uses `FamilyDisc.cartierDiagramStatement` for the overlap maps.
The group hypotheses persist under pullback. The field space is affine by
base change of $χ$, so `HiggsFiber.fixedFieldEquivalence` followed by
`FamilyDisc.indexedPairGluing` gives the first equivalence. The second is
`FamilyDisc.indexedTorsorGluing` applied to the pulled back group. These
are equivalences of categories on each test algebra. They do not identify
the quotient by local Picard actions or assert properness.
