# Normalizing the rank face and taking its Frobenius mate

Fix a size $t$ of cuspidal support and a standard subset $K$ of that size.
Use the full finite-length rank categories in `Connected.Rank` and
`Connected.Parabolic`. Write $S,R$ for standard and opposite Jacquet and
$I,J$ for standard and opposite induction at $K$. Here $F$ denotes `action`,
the restriction of the rational Aubert functor. Composition in the formulas
below is in ordinary function order.

## The Jacquet comparison

`actionJacquet` is an isomorphism $\alpha:SF\simeq R$. The identity
functor on the Levi is written explicitly in the Lean target. The map is
the following composite after inclusion into smooth Levi representations.

1. Apply $S$ to `actionIso`, which identifies $F$ with the terminal
   rank functor $D_G$ on this category.
2. Apply the inverse of `rationalRankFaceIso` to pass from $SD_G$ to
   $D_{M_K}R$. Use the cocharacter `standardCocharacterForDuality` of
   the opposite Jacquet functor, and fix one lift of `longestRep` by
   `QuotientGroup.mk_surjective` for the whole rank category. The equality
   of lengths comes from `rationalAubertFace_length`, using
   `rationalAubertExact` and `rationalAubertFace_exists` on all faces.
3. Apply `rationalCuspidalTerminalIso` at $RX$. Indeed `levi_card` gives
   the full rank $t$ for this Levi, whose simple roots receive their order
   from $K$ via `faceLeviRootEquiv`. This is the inverse to the terminal
   component of the augmentation.

`terminalJacquet` combines steps 2 and 3. The private construction
`liftFace` uses the two definitional identifications after inclusion and
lifts the composite by full faithfulness on functor categories. Thus the
normalization is part of the map itself. No independence of the chosen lift
is asserted.

## First adjunctions

Take $b:S\dashv I$ and $b':R\dashv J$ to be `frobenius` and
`oppositeFrobenius` with the specified parabolic charts. `actionInduction`
is $\phi:I\simeq FJ$, the inverse of the mate of $\alpha$. Writing
$\eta,\epsilon$ for the unit and counit of $b$, and priming those of $b'$,
`actionInduction_unit` and `actionInduction_counit` give
$$
 \phi_{RX}\,I(\alpha_X)\,\eta_{FX}=F(\eta'_X),\qquad
 \epsilon'_Y\,\alpha_{JY}\,S(\phi_Y)=\epsilon_Y.
$$
These are `AdjunctionLift.UnitCompat` and `AdjunctionLift.CounitCompat`
by `InductionMates.mates_unit` and `mates_counit`, respectively. They hold
on all objects of the two rank categories.

This construction derives the maps from the indicated Library declarations.
For the directions of the comparisons see Cheng and Kaletha, *The Aubert
and Bernstein involutions for disconnected groups*, §2.6 leading to
`pro:dguniq` and §3.8, proof of `pro:dhctr` (literature
`cheng-kaletha-2607-10660-v1`, `2607.10660.tex`, SHA-256
`fc746ea76fb5e30e7379ddaf477663d87598b16d8b6e2e133bb7a05296175f22`).
The specific choice of map above is internal.
