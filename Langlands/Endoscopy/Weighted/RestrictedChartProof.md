# Comparing centralizers at a restricted parameter

`restrictedChart` proves `RestrictedChartStatement`.

Take a Galois element and write $v$ for the Levi Weyl twist of the restricted
chart. The action condition in `ParameterRestriction` supplies a second Levi
Weyl element $u$ compensating for the change of pinned actions. The backward
Weyl condition applied to $vu$ produces the original twist $w$. Applying
$w^{-1}$ to both sides of the proposed action identity reduces it to the
condition defining $u$. Rationality in the new coordinates follows by
substitution into the given rationality equation.

Now assume $X$ is regular and the Weyl group order is invertible in the
separable closure. For two charts on the original datum, let their twists
at the same Galois element be $a$ and $b$. Both actions evaluate under $X$ to the same Galois
translate, so $ab^{-1}$ fixes $X$. By `toralRegular_free` the twists agree,
and `ToralChart.action_eq` follows. Thus the comparison $ed^{-1}$ of their
integral character lattices intertwines the actual Galois actions.

`chart_hom` uses fullness of `MultiplicativeTypeGroup.characterFunctor` to
obtain a morphism of tori over the ground field with this geometric
pullback. Apply the construction again with the charts swapped. The composites act identically on all
characters because the charts are surjective. The faithfulness lemma
`torusHom_ext` proves the two inverse identities and uniqueness of the
isomorphism with the prescribed pullback.
