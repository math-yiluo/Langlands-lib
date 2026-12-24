# The geometric cochain in rational pinning coordinates

This module separates the root product from the two normalizer words in
the geometric part of the comparison of Mœglin–Waldspurger I.6.3(13) with
the Lie splitting. All products in the ambient simply connected group
retain their indicated order.

`PinnedTorus.based` conjugates the torus inclusion by the conjugator of
the group pinning. It is injective. In these coordinates `based_action`
expresses the torus action by Galois action followed by conjugation by the
transported group word. Indeed the torus elements in the pinning coordinate
identity commute with every torus element and cancel in conjugation.

For group and Lie words $n,m$ in their rational pinning coordinates set
$$
R_\sigma(n,m,g)=n\,\sigma(g)\,m^{-1}g^{-1}.
$$
`normalizerRatio_boundary` proves that replacing $g$ by $j(v)g$ multiplies
the ratio by $j(v^{-1}w)$ when the ratio lies in the torus $j$ and
$j(w)=n\sigma(j(v))n^{-1}$. The discrepancy $g$ of the two pinnings is
the group conjugator times the inverse of the embedded Lie conjugator.

`LieSplitting.normalizers` uses `relative_coord` and the torus restriction
of the orbit embedding. Removing the group coroot product and restoring
the Lie coroot product leaves precisely this ratio. `based_ratio` inserts
an additional torus factor. For `DiagramTransferRoots.geometric_ratio`
assume the shifted group product `special` and the Lie coroot product
specified by `lieData`. The auxiliary factor of `fullPoint` then gives the
product of `combinedData` times the ratio by `combined_product`.
