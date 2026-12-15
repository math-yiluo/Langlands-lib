# Spherical replacement in twisted coordinates

Let $e$ identify one restricted product coordinate with a local group $G$. Given a compact open subgroup $J$ of $G$, a corner test $a$ for $J$, and a function $b$ on that coordinate, `kpTwistedConvolution` is the integral

$$
y \longmapsto \int_G a(x)b(e^{-1}(x)^{-1}y)\,d\mu(x).
$$

Here $\mu$ is the same Haar measure used to form the corner. This is the Bochner integral with its usual Lean convention for nonintegrable functions.

`isKPSphericalReplacement_twisted` assumes compatibility of the two embeddings into the adelic group, left invariance of $b$ under the transported level, and an irreducible admissible isotypic model on $G$ whose $J$-fixed space is a line whenever nonzero. It gives `IsKPSphericalReplacement` with the canonical isotypic character at $a$ as multiplier, including when the fixed space vanishes.

The proof transports the topological properties and Haar measure of $G$ back to the coordinate. It uses `Corner.pullback` at the inverse image of $J$, `IsKPL2RightTranslationIsotypic.comp_group` for the model and `fixedVectors_comp_mulEquiv` for the dimension bound. The convolution identity follows by `integral_map_equiv`. The multiplier is identified by `kpIsotypicCharacter_eq` and `Character.distribution_cornerTestFunction_pullback`.
