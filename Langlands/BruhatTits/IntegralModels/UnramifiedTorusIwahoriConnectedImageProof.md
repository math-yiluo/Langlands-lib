# The torus Iwahori subgroup as the image of a connected smooth model

The theorem `Langlands.BruhatTits.IntegralModels.unramifiedTorusIwahoriConnectedImage`
proves `UnramifiedTorusIwahoriConnectedImageStatement.{u}` at an arbitrary
universe `u`. Its auxiliary declarations are in the namespace
`Langlands.BruhatTits.IntegralModels.ConnectedImage`.

## Source and witness

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), source ID
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Definition 2.5.13 (printed p. 90, PDF p. 121) defines `T(K)^0` as the image
of `T(L)^b` under the norm. Lemma B.3.1 (printed p. 657, PDF p. 688) gives
the smooth model `R_{o_ℓ/o} 𝔾ₘ` with geometrically connected special fibre
and identifies its integral points with the maximal bounded subgroup.
The proof of Corollary B.8.7 (printed p. 683, PDF p. 714) uses the norm
from `R_{L/K}(T_L)` to `T`.

Write `K = inertiaFixedField F`, `O = fixedFieldIntegers F` and `O_L` for
the valuation ring of `intermediateValuation F L`. The split hypothesis
gives a finite type `I` and `σ : T_L ≅ 𝔾ₘ^I`. The proof uses
`S = Res_{(I → L)/K} 𝔾ₘ`, the source's Weil restriction
`R_{L/K}(T_L)` expressed using `σ` and the product algebra `I → L`.
The model `W = Res_{(I → O_L)/O} 𝔾ₘ` is `ConnectedImage.model`.
The homomorphism `ConnectedImage.normMap` sends split coordinates to
`Res_{L/K} T_L` and then applies the algebraic norm to `T`.

## Proof

`mem_characterValuationKernel_iff_exists` applies the split-coordinate
kernel comparison to the predicate of belonging to `W(O)`. The model
comparison `mem_model_integralPoints_iff` identifies this predicate with
valuation one in every coordinate. The kernel is therefore exactly the
image of `W(O)` under `splitPoint`.

`map_model_integralPoints` proves equality of two subgroups of `T(K)` by
inclusion in both directions. An image point from `W(O)` is the rational
norm of its `splitPoint` by `map_normMap`. Its `splitPoint` belongs to the
character-valuation kernel by the preceding comparison. Conversely,
membership in `torusNormIwahori` supplies a point in the kernel with the
given norm. The kernel comparison supplies a point of `W(O)` with this
split point, and `map_normMap` identifies its image with the given norm.
The equality of split points is transported through `rationalNorm`.

`unramifiedTorusIwahoriConnectedImage` uses `IsSplitTorus.isAffineHom`
and `IsSplitTorus.smooth` to obtain the affine and local finite-type
instances for `T_L`. With the finite projective `O`-module `I → O_L`,
`WeilGm.integralModel_isSmooth` and `WeilGm.geometricallyConnected` give
smoothness and geometrically connected fibres of `W`. The witnesses
`S`, `W` and `normMap` then have the required image by
`map_model_integralPoints`.

The model and the integral-point comparison are in
[WeilModel](ConnectedImage/WeilModel.md). The split-point and norm
calculations are in [SplitNorm](ConnectedImage/SplitNorm.md).
