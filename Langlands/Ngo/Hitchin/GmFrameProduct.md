# Products of frame torsors

For line bundles $L, M$ on $Y$, this module shows that a contracted product of
torsors isomorphic to the frame torsors of $L$ and $M$ maps to the frame torsor
of $L \otimes M$ (`nonempty_productHom`). Mathematically, the tensor product of
frames $\mathcal O \simeq L$ and $\mathcal O \simeq M$ is a frame
$\mathcal O \simeq L \otimes M$, and this pairing is balanced for the scalar
actions, so it descends to the contracted product.

## Frames as trivializations

`toTriv a s` reads a frame $s : a^*\mathcal O_Y \simeq a^*L$ as a
trivialization $a^*L \simeq \mathcal O_X$ of the pulled-back module, using
`pullbackUnitIso a`; `ofTriv` is the inverse construction (`toTriv_ofTriv`,
`ofTriv_toTriv`, `toTriv_injective`). Under this correspondence:

- precomposing with the scalar of a unit $r$ composes the trivialization with
  the automorphism `scalarAut a r` of the structure sheaf (`toTriv_unit_comp`);
- restricting a frame along $g$ evaluates the trivialization with
  `evaluateFrame` (`toTriv_pullHom`), via `pullHom_iso_hom_hom` (restriction of
  a morphism of pulled-back lines on underlying modules) and
  `evaluateFrame_inv`.

## Tensor products of frames

`tensorLine L M` is the line bundle
`LineBundle.tensor pullbackTensorComparisonIsIso L.of M.of`, where
`Langlands.Scheme.Modules.pullbackTensorComparisonIsIso` supplies the
compatibility of module pullback with tensor products. `frameTensor a s t` is
the frame corresponding to `tensorPullbackTrivialization` of the two
trivializations (`toTriv_frameTensor`). From the library lemmas
`tensorPullbackTrivialization_trans_left` and `_trans_right` it follows that a
scalar on either factor becomes the same scalar on the tensor frame
(`frameTensor_unit_comp_left`, `frameTensor_unit_comp_right`); from
`evaluateFrame_tensorPullbackTrivialization`, that the tensor frame commutes
with restriction (`frameTensor_pullHom`, `frameTensor_restrict`).

## The balanced map

`frameMul L M` is the map $X_L \times X_M \to X_{L \otimes M}$ of frame torsors
(over $Y$) whose point is the tensor product of the two projected frames, so
that on points it is `frameTensor` (`frameMul_spec`). It is equivariant in each
factor separately (`frameMul_smul_left`, `frameMul_smul_right`).

Given torsor arrows $e_P : P \to X_L$ and $e_Q : Q \to X_M$, `productMap`
composes $e_P \times e_Q$ with `frameMul`; it is balanced
(`productMap_smul_left`, `productMap_smul_right`). For a contracted product
$D$ of $P$ and $Q$, `ContractedProduct.existsUnique_desc` factors
`productMap` through $D$, and `ContractedProduct.local_lift_ext` with the
left action on $D$ shows the factorization is equivariant. As an equivariant
map of torsors it gives the arrow in `nonempty_productHom`.
