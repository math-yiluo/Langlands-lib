# Naturality of the Galois description of the localization kernel of tori

The module `Langlands.Stabilization.Elliptic.TorusShaGaloisNatural` proves that the steps from
torsor classes to invariant idèle-class tensors are natural in a morphism of tori $p : T \to D$
over a number field $F$.

## Cohomology and points

`h1Map` is the map on nonabelian first cohomology induced by an equivariant homomorphism of
coefficient groups (`h1Map_mk`). `pointMap` is postcomposition with a group-scheme homomorphism on
points with coefficients in an algebra (the Library's `affinePointsTarget`);
`affineMap_pointMap` shows that it commutes with change of coefficients, and `pointMap_smul` that
it is Galois equivariant on geometric points. `galoisClass_map` is the naturality of the Galois
class of torsor classes: the Galois class of the image of a torsor class under
`NumberFieldHasseKernel.map` is the image of its Galois class under `h1Map`.

## Adelic points and the connecting map

`adeleMap` is the map induced by $p$ on points over the geometric adèles; it commutes with the
diagonal (`diag_adeleMap`) and with the Galois action (`conj_adeleMap`). It induces `quotMap` on
$T(\bar{\mathbb A})/T(\bar F)$ (`quotMap_mk`, `quotMap_smul`) and `fixedMap` on Galois-fixed classes.
`connecting_natural` is the naturality of the connecting map of
[TorusHasseConnecting](TorusHasseConnecting.md):
$\text{connecting}_D \circ \text{fixedMap}\,p = \text{h1Map}\,p \circ \text{connecting}_T$, proved by
comparing the connecting cocycles of a lift and of its image (`cocycle_val`).

## Evaluation of idèle-class tensors

`cocharacterValue_comp` shows that the value of a cocharacter followed by $p$ is the image under
$p$ of the value of the cocharacter, for any coefficient algebra (generalizing the Library's
`cocharacterValue_comp_baseChange`). Hence `adelicEvaluation_comp`: evaluation of cocharacters at
idèles is natural in the torus, and `evalTensor_natural`: the evaluation
`GlobalTateNakayama.evalTensor` of idèle-class tensors intertwines
$1 \otimes \text{latticeMap}\,p$ (see [TorusShaLattice](TorusShaLattice.md)) with `quotMap`.
