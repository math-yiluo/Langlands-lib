# The Cartan matrix of a Tits index from a split pinning after a field extension

The absolute Cartan matrix of a semisimple group `G` over a field `F` does not depend on the
pinning used to compute it. This module states that independence in the form needed when the
pinning lives over a field extension.

## Statement

`TitsIndexData.exists_cartan_equiv_of_splitPinning`: let `F` and `L` be fields with an algebra
map `F → L`, let `G` be an affine group scheme locally of finite type over `F`, let `d` be a
Tits index of `G` (`TitsIndexData`), and let `q` be any split pinning (`SplitPinning`) of the
base change `G_L`. Then there is a bijection `v` from the simple vertices of `d`
(`d.Vertex`, the simple roots of the absolute pinning of `d` over the separable closure of `F`)
to the simple roots of `q` such that the Cartan pairings agree:
`q.rootDatum.pairing (v a) (v b) = d.cartan a b`.

No hypothesis is placed on `L`: it need not be separably closed or algebraic over `F`, and
`q` need not come from a Tits index of `G_L`.

## Proof

The proof is that of `TitsIndexData.exists_cartan_equiv_of_fieldExtension` in
`LocalTypeDIsotropy`, with the split pinning `q` in place of the pinning of a Tits index of
`G_L`. Let `E` be an algebraic closure of `L`, and embed the separable closure `F_s` of `F`
into `E` over `F` (`IsAlgClosed.lift`). The pinning of `d` over `F_s` and the pinning `q` over
`L` both extend to split pinnings `pE` and `qE` of groups over `E`; these groups are
isomorphic, since both are base changes of `G` along `F → E`
(`baseChangeFieldTowerIso`). Their root data are therefore equivalent
(`nonempty_rootDatumEquiv_of_iso`), and composing the equivalence with a Weyl group element
makes it carry the base of `pE` onto the base of `qE`
(`StarActionIndependence.exists_weyl_comp_preserves_base`). The resulting bijection of simple
roots, transported back along the identifications of simple roots before and after base
change (`SplitPinning.baseChangeSimpleEquiv`), preserves the pairing because root datum
equivalences preserve it (`SplitPinning.baseChangeRootDatumEquiv`).

## Use

The type E₆ case of the standard Levi complement statement identifies the Dynkin types of
subgroups of `G` from split pinnings constructed over an algebraically closed extension field
rather than from Tits indices over that field.
