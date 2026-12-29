# Descent of a local adjustment in global torus coordinates

In the construction of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.2, the ordinary image of the adjusted point need only be fixed by the decomposition group at the chosen place. `localAction` restricts the global cocharacter action to this group using the embedding determined by the global setting.

`adjusted_weil` takes a point of the global dual torus mapping to the adjusted matrix in a model of the endoscopic Galois form. Over the inverse of a local Weil element, the lift fixing that matrix differs from the model's lift by a dual group element. Centrality gives the same conjugation on the point. Injectivity of the torus embedding and compatibility of the Weil projections give invariance under the projected Weil element, with the inverse accounted for by duality.

The cocharacter action is trivial on a finite extension's fixing subgroup. The preimage of a coset under the decomposition map is open, so local Weil density proves `adjusted_decomposition`. Applying the local augmentation criterion yields `existsUnique_adjusted_place` for every quotient torus point above the adjusted matrix. Its conclusion concerns the actual completed reductive pair. No adjustment over the global Weil group is assumed.
