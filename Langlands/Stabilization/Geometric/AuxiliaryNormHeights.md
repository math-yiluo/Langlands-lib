# Norm characters at a relative place

The local stable map for a global supplementary datum in Arthur, *A stable trace formula III*, §3, pp. 28–30, contributes an exceptional factor to (3.12′) on pp. 39–41. The places used in the product are restricted by the relative-height condition in §2, pp. 23–26. This module derives a support estimate from a comparison of characters for the local norm. It makes the comparison an explicit input.

Fix a global homomorphism $i:N\to R$, a base change $b$ to the nonarchimedean field, the local source Levi and ambient test spaces, and an `AuxiliaryProjection` $P$. Denote the base group of the auxiliary extension by $H'$ and its semisimple parameter map by $Q$. `NormCharacters` consists of the following data.

* An additive pullback from rational characters of $N_b$ to those of $H'$. Each rational character of $H'$ has a positive multiple in the image.
* An additive map from rational characters of $R_b$ to rational characters of the local ambient group, fixed by its twist.
* For a point $x$ of $H'$ and character $\chi$ of $R_b$, the logarithmic height of $x$ on the pullback of $i_b^*\chi$ equals the source Levi height of the norm of $Q(x)$ on the corresponding restricted fixed character.

The dual of the pullback is injective by cancellation of positive multiples over $\mathbb R$. `ambientReal` subtracts the height of the image of the Levi origin from a realized ambient height and evaluates on the fixed characters. These values are additive on characters because the difference is again a realized logarithm. The subtraction cancels the translation in `leviHeight` exactly.

`projectedValuation_surjective` lifts a lattice element first to the actual valuation image, then to a base point and finally to an auxiliary point. For a chart equal to `projectedValuation`, this permits the norm formula and `P.norm_height` to be applied at every index. `ambient_compatibility` identifies the ambient projection after the real dual map with `ambientReal` after `P.ambient`.

`relative_lift` takes a supplementary datum localized at a finite place, a linear map into a subspace of the full central orbital image, and its `RealizesAt` identity. Assume the local group $R_b$ is connected reductive, the map on relative heights is injective and the projection $\pi$ of global $N$-heights has trivial kernel on the relative subspace. Let $p$ map real heights of $H'$ to the same finite-dimensional Hausdorff real vector space. When the localization is elliptic, assume the central lift is surjective, $p$ kills the logarithms of the projected central lifts, and the character data above exist with $p$ equal to the dual map followed by local-to-global projection and $\pi$. No identification of $b$ with a completion is inferred from the type of the localized datum.

The conclusion is a linear choice of full central almost compact tests. Their closed supports over compact sets for $p$ applied to the logarithm downstairs are compactly bounded modulo the lifted centre. Their stable slices and all geometric pairings are the prescribed ones. In the elliptic case `finite_relative` and `invariant_projected` supply the hypotheses of `supplementary_lift`. In the nonelliptic case the given map vanishes by `RealizesAt` and the zero lift works. Thus the representative map also vanishes there.
