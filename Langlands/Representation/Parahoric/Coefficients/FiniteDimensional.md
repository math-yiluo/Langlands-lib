# Parahoric functors on finite-dimensional representations

`Langlands.Parahoric.Coefficients.FD k G` is the full subcategory of
`S k G` on smooth representations finite-dimensional over $k$. For a
field in universe $v$ and groups in universe $u$ the carrier universe is
$\max(u,v)$, as for the smooth functors. Take $G$ profinite of invertible
pro-order over $k$ and `D : Parahoric.Pair ι`. Restriction preserves
finite dimension since it is a subspace of the pullback. Thus `fdRes`
exists for any such pair. `fdResAut` and `fdSwapRes` assume `D.IsProduct`.

Take $L$ profinite of invertible pro-order as well. The subspace $RIM$
generates $IM$ as a $G$-representation (`ind_generated`). Indeed, if a
subrepresentation contains that subspace, an equivariant projection onto
it restricts to the identity and so equals the identity by `res_ext`.
For a closed bijective product, $RIM\simeq M$ by the right counit. If $M$
is finite-dimensional, choose a finite basis of $RIM$. Its finitely many
$G$-orbits are finite by compactness and smoothness. Their span is a
finite-dimensional subrepresentation containing $RIM$ and hence all of
$IM$ (`ind_finite_of_product`). This constructs `fdInd D hG hL h` without
choosing compatible levels.

`fdRes_obj`, `fdInd_obj`, `fdRes_map` and `fdInd_map` identify objects
and morphisms with those in the smooth categories. Both adjunctions
`fdRightAdj` and `fdLeftAdj` lift the smooth unit and counit components,
using faithfulness of the inclusions for the identities. `fdUnitIso`
uses the left unit and right counit as its two maps. `fdSwapInd` lifts
the comparison with the opposite induction. `fdInd_irreducible` and
`fdRes_simple_or_zero` give the simple-object statements, including
invertibility of the left counit for nonzero restriction. `fdRecoveryIso`
and `fdNontrivial_res_iff_ind` keep the recovery and characterization of
the essential image on simples inside the finite-dimensional categories.

This develops `Langlands.Representation.Parahoric.FiniteDimensional` for
fields of invertible pro-order. Compare Dat, arXiv:math/0607405v1,
§2.5 and Corollaire 2.9, pp. 6–8, and Crisp–Meir–Onn,
arXiv:1607.04486v1, Definition 2.7, p. 8, Theorem 2.15, pp. 9–10, and
Theorem 2.20(1–3), p. 12. The finite-dimensionality argument follows
from the smooth adjunction and compact orbits over this same field.
