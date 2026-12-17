# The marked pair on a geometric fibre of the split family

`Langlands.Ngo.Hitchin.splitCameralPair` proves `SplitCameralPairStatement`.
The comparison concerns the inertia and stabilizer of the marked component
in Ngô’s construction, as formulated in `SplitCameralPair`. The same pair
is obtained on every normalization of the split curve at the restricted
parameter.

## The split action and change of parameter

Write $Y_a$ for the split family over $S$. The maps `toral`, `frame` and
`param` project to $T$, $P$ and $S$. Together they determine any morphism
into $Y_a$. Indeed, the frame already determines the point of $X$, so the
parameter gives the remaining coordinate of $S\times_B X$. The cameral
pullback and `frame_square` then give `coordinate_ext`.

For a parameter change $z:S'\to S$, let $c$ be the restricted section.
`change_parameter` constructs $j:Y_c\to Y_a$ by lifting first to the
cameral cover and then to the pullback of $P$. Pasting these squares with
`family_isPullback` exhibits $Y_c$ as the pullback along $z$. The map $j$
preserves the toral and frame coordinates.

An element $(w,d)$ fixes the parameter and sends a frame $r$ to
$r'=\operatorname{deck}(d)(r)$. By `transform_fst` and
`invariantPullback_act`, the new toral coordinate is the action of
$\operatorname{coord}(w)(r')$ on the original toral coordinate. In
`act_toral` these two inputs are the projections of a morphism to
$H\times_X T$. Equality on both projections, followed by `coordinate_ext`,
proves equivariance of $j$.

## The fibre normalization

Take $S'=\operatorname{Spec}K$ and $z=g\circ s$ with $s$ the given
geometric point of $N$. For the family $q:Y_a\times_S N\to N$,
`NormalizationQuotient.geometricallyReduced` uses the reduced curve family
and its simultaneous normalization to give geometric reducedness. The
fibre over $s$ is therefore reduced, and properness of $q$ makes it
Noetherian. Pasting pullbacks identifies this fibre with $Y_c$.

`normalize_fibre` composes the normalization supplied by
`simultaneousNormalizationFibers` with this isomorphism. The finite,
normal-source, birational characterization `isCurveNormalization_iff`
shows that the resulting map $\mu:Z_s\to Y_c$ is a normalization.
`fibre_equivariant` checks compatibility with the action by projecting to
$Y_a$ and $\operatorname{Spec}K$. The first projection uses equivariance of
the simultaneous normalization and of $j$, and the second is invariant.

## The mark on an arbitrary normalization

The section pulls back to a $K$-point of $Z_s$. The projection formulas
for $\mu$ and $j$ give the prescribed toral and frame coordinates and
the identity parameter. For any other normalization $\nu:Z'\to Y_c$,
`IsCurveNormalization.existsUnique_iso` gives an isomorphism
$e:Z_s\simeq Z'$ over $Y_c$, so transporting the section gives a mark.

To see uniqueness, `coordinate_ext` identifies the images of two marks on
$Y_c$. Regularity puts this image over the open where the cameral map is
étale by `CameralReducedProof.etale_restrict_pullbackSnd`. The projection
forgetting the frame is also étale. Their restrictions over the smooth
curve $X_K$ thus give a smooth, hence normal, open of $Y_c$. The restriction
of $\nu$ there is an isomorphism by `IsCurveNormalization.isIso_morphismRestrict`.
Factoring both lifts through the restricted source proves equality of the
morphisms from $\operatorname{Spec}K$.

Finally `transport` conjugates the geometric fibre action by $e$. Its
compatibility with $\nu$ makes the map to $X_K$ invariant, so `actionOver`
gives an action in the required slice. `StratifiedMonodromy.componentPair_iso`
identifies inertia and stabilizer at the corresponding marked points, in
that order. In particular the comparison preserves the geometric fixed
points used to generate inertia.
