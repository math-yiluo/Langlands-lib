# Lifted group comparison for a tame splitting extension

`Langlands.Geometry.Building.TameLiftedGroupsSplitStatement` is the restriction
of `TameLiftedGroupsStatement` to a connected reductive affine group `G` over
`F` having a split maximal torus after extension to `l`. The added hypothesis
gives a torus over `l` and its inclusion into `G_l`, with split source and
maximality among algebraic tori. No equality of the two split ranks is required.

Use a valid KP assignment satisfying unramified descent. Let `l/F` be finite
Galois with compatible valuations and ramification index `e` prime to the
residue characteristic. Take compatible towers through the maximal unramified
extensions `K` of `F` and `L` of `l`, with `L/K` cyclic Galois of degree `e`
and normalized orders related by `ord_L(a) = e ord_K(a)` for `a` in `Kˣ`.
Use a Galois building action and a tame descent embedding `emb` for it.

Choose independent unramified lifts of the two apartments. Write a point and
its image as `g • x` and `h • z`, using the apartment maps implicitly. For
`r > 0` let `M` be the minimal congruent Moy–Prasad group in the first lift
at the image of `x` and depth `r`, conjugated by the extension of `g`.
Let `N` be the corresponding group in the second lift at the image of `z`
and depth `e r`, conjugated by the extension of `h` and transported through
`(G_l)_L ≅ G_L ≅ (G_K)_L`. The assertion is that the preimage of `N` under
`G(K) → G_K(L)` is `M` and that `N` is stable under `Gal(L/K)`.

This is the positive constant-depth comparison motivated by Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §12.9.1, Theorem 12.9.2
and Proposition 12.9.4 (pp. 463–465), with the unramified construction of
§9.8.2. The extra splitting condition permits a comparison through the Weil
restriction of a split torus. It is imposed here on the upper local group so
that it is available before either apartment lift is chosen.
