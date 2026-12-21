# Corollary 8.2 of the stable trace formula

Module `Langlands.Stabilization.Geometric.UnramifiedGroupTransfer`. It states Corollary 8.2 of
J. Arthur, *A stable trace formula I. General expansions*, Doc. Math. 7 (2002), §8, pp. 107–108.
Let `V ⊆ S` be finite sets of places, with `S` large, and let `(G, ζ)` be such that `V` contains
`V_fund(G)` and `V_ram(G, ζ)`. For `G' ∈ 𝓔_ell(G)` with quasisplit group `G̃'` and for
`f ∈ H(G_V, ζ_V)`, the corollary says

`(8.3)  (ḟ_S)' = (f')_S`.

Here `ḟ_S = f u^V_S` is the product of `f` with the unit `u^V_S` of the unramified Hecke algebra
on `S ∖ V`, and `f'` is the transfer of `f` to `G̃'`. For `a ∈ SI(G̃'_V, ζ'_V)`, Arthur sets
`(a)_S = a u^{V,G̃'}_S` if `V ⊇ V_ram(G̃', ζ')` and `(a)_S = 0` otherwise, where `u^{V,G̃'}_S` is
the image of the unit of `G̃'` in `SI(G̃'^V_S, ζ'^V_S)`. In particular `(ḟ_S)'` vanishes unless
`G'` belongs to `𝓔_ell(G, V)`, the set of elements of `𝓔_ell(G)` that are unramified outside `V`.
Arthur obtains the corollary by setting `M = G` in Proposition 8.1, stated in the module
`Langlands.Stabilization.Geometric.UnramifiedLeviTransfer`.

This file states the corollary in two parts and does not prove it. It imports the modules
`Langlands.Stabilization.Geometric.UnramifiedLeviTransfer` (the structure `UnramifiedLeviSystem`)
and `Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients` (the structure
`GlobalCentralTorus.UnramifiedProduct.Indexed`).

## Proposition 8.1 for `M = G`

For `M = G` and an elliptic endoscopic datum `G'` of `G`, the set `𝓔_{G'}(G)` has the single
element `G'`, with coefficient `ι_{G'}(G, G') = 1`, and for the quasisplit group `G̃'` the set
`𝓔_{G̃'}(G̃')` has the single element `G̃'`, so that `𝓔⁰_{G̃'}(G̃')` is empty. The structure
`UnramifiedLeviSystem` does not contain these facts, and the statement takes them as hypotheses.

`UnramifiedGroupTransferStatement` says: let `X : UnramifiedLeviSystem`, let `p` be a pair and
`m : X.Datum p` a datum, and let `e₀ : X.Ext p m` be an element such that

- `e₀` is the only element of `X.Ext p m`, and `X.coeff p m e₀ = 1`;
- for the target pair `X.target p m e₀`, the element `X.self` is the only element of the set
  `X.Ext` attached to its trivial datum;
- the pair `p` and the datum `m` have a local model (`X.LocalModel p m`).

Then for every `ℓ' ∈ X.datumClasses p m`, with image `ℓ = X.image p m ℓ'`, the function (8.1)
`X.transferred p ℓ` equals `X.transferred` of the target at the element `X.transport p m e₀ ℓ'`
(through `X.stableIncl`) if `X.Unramified (X.target p m e₀)`, and `0` otherwise. In Arthur's
notation: `r^G(ℓ) = r^{G̃'}(ℓ')` if `V ⊇ V_ram(G̃')`, and `r^G(ℓ) = 0` otherwise.

As in Proposition 8.1, Arthur's hypothesis `V ⊇ V_fund(G)` enters only through the local model.

## The identity (8.3) on the stable bases

`UnramifiedTransferMatchingStatement` states (8.3) through the values of the transferred linear
forms (`DistributionBasis.endoscopic`) on the stable elements `Δ` of the bases for `G̃'`. Its data
are:

- a global `K`-group `G` and a group `H` standing for `G̃'`, with central tori `Z`, `Z'` and
  characters `ζ`, `ζ'`, and bases `DV`, `DS` for `G` and `DV'`, `DS'` for `H`, on `V` and on `S`;
- unramified products `P`, `P'` with indexings `I : P.Indexed` and `I' : P'.Indexed`, so that a
  product `d × σ^V_S(ℓ)` is the single basis element `productE d ℓ`;
- tests `u`, `u'` on `S ∖ V`, standing for the units of `G` and of `G̃'`, and a proposition
  `unram` standing for `V ⊇ V_ram(G̃', ζ')`;
- maps `imageV : DV'.ΔE → Option DV.ΔE` and `imageS : DS'.ΔE → Option DS.ΔE`, sending an element
  of the extended endoscopic basis of `G̃'` to its image in the extended endoscopic basis of `G`,
  or to `none` when it has no image, and a map `ell : I'.Stable → I.Stable`, the map `ℓ' ↦ ℓ`.

The hypotheses are:

1. the image of a product is the product of the images:
   `imageS (I'.productE d' ℓ') = (imageV d').map (fun d => I.productE d (ell ℓ'))`;
2. (8.2) for `M = G`: for `ℓ' ∈ I'.stableClasses`, `I.stableUnramifiedOrbital u (ell ℓ')` equals
   `I'.stableUnramifiedOrbital u' ℓ'` if `unram` holds and `0` otherwise. For `u` and `u'` the
   units, these are the functions `r^G(ℓ)` and `r^{G̃'}(ℓ')` of (8.1), so this is the conclusion
   of `UnramifiedGroupTransferStatement` read on the bases;
3. `f'` is a transfer of `f` on `V`: at each `d' ∈ DV'.Δ` the value of `f'` is the value of `f` at
   `imageV d'`, or `0` if there is no image;
4. every element `d` of `DS'.Δ` is a product `I'.productE d' ℓ'` with `d' ∈ DV'.Δ` and
   `ℓ' ∈ I'.stableClasses`, or else `f' ⊗ u'` has value `0` at `d` and `f ⊗ u` has value `0` at
   `imageS d` (the value `0` when there is no image). Here `f ⊗ g` is `P.tensor f g`. In other
   words, the products cover the union of the supports of the two sides of (8.3).

The conclusion is that `(f')_S`, which is `P'.tensor f' u'` if `unram` holds and `0` otherwise, is
a transfer of `ḟ_S = P.tensor f u` on `S` in the same sense: at each `d ∈ DS'.Δ`, its value equals
the value of `P.tensor f u` at `imageS d`, or `0` if there is no image. When `unram` fails, the
conclusion says that `ḟ_S` has value `0` at every image of an element of `DS'.Δ`, which is
Arthur's remark that `(ḟ_S)'` vanishes unless `G' ∈ 𝓔_ell(G, V)`.

The two parts are stated on different data: the first on an `UnramifiedLeviSystem`, the second on
bases. The second takes the conclusion of the first as its hypothesis 2, with `X.transferred`
read as `stableUnramifiedOrbital`; the module does not construct an `UnramifiedLeviSystem` from
bases.

## The corollary

`UnramifiedGroupCorollaryStatement` is the conjunction of `UnramifiedGroupTransferStatement` and
`UnramifiedTransferMatchingStatement`.
