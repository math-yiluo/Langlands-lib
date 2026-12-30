# Reflection representatives in a larger chart

`Rechart.lift_eq` compares the representative in `Chart.IsRootLift` with the pinned representative in a chart containing the subgroup. This is the rank-one calculation for `FacetRechartStatement`. An equality of points in the larger group lets one compute the action on root lines outside the subgroup as well.

Suppose the larger chart's root vector for $a$ comes from a simple vector for $d$ by a word with representative $w$. Write $\dot s_d$ for `m.simpleLift d`. In the larger chart the image of the subgroup representative is

$$
w\bigl(d^\vee(c^{-1})\dot s_d\bigr)w^{-1},
$$

where all points are embedded using the larger chart and $c$ is the tangent scalar in `IsRootLift`.

## Comparing the two tori

Write $M$ for the subgroup chart, $C$ for the larger one, $j$ for the inclusion and $C'$ for the recharting of $C$ by the image of $w$. In these coordinates the subgroup inclusion $J$ is the base change of $j$ conjugated by the two chart frames. The lemmas `inclusion_point` and `inclusion_lie` give

$$
\operatorname{embed}_{C'}(J(x))=j(\operatorname{embed}_M(x)),\qquad
\operatorname{move}_{C'}(dJ(X))=dj(\operatorname{move}_M(X)).
$$

Here `embed` and `Chart.Placement.move` pass from pinned coordinates to geometric points and tangent vectors. The identity `embed_adjoint` relates these two operations by equivariance for the adjoint action.

Every point of the larger torus lifts to the smaller torus by `simpleWord_conjugates` and the torus clause of `Chart.Restricts`. The inclusion of the smaller torus into the ambient group is closed. Smoothness and density of points over the separable closure therefore give a morphism from the larger torus to the smaller one factoring the larger torus inclusion. Its pullback on characters is the inverse word action in the common coordinates. Indeed, the point given by this morphism and the lift given by `Chart.Restricts` agree in the ambient group. Injectivity of the closed immersion and `WeightImage.point_injective` give equality in the smaller torus. Evaluating characters there and applying `Chart.character_ext` proves the formula.

Let $f$ denote this torus morphism and $W$ the action of the word on the common character lattice. In chart coordinates $f^*(\chi)=W^{-1}\chi$. In particular the subgroup root pulls back to the simple root $d$, since `word_weight` identifies the weight of the nonzero word vector with $a$. For every character $\chi$, `word_pairing` gives

$$
\langle W\chi,f_*(d^\vee)\rangle
=\langle\chi,d^\vee\rangle
=\langle W\chi,a^\vee\rangle .
$$

The first equality uses functoriality of the lattice pairing. The second uses Weyl invariance and the pairing in `LeviCoordinates`. Surjectivity of $W$ and separation of cocharacters by characters give the required coroot equality by `FixedSubtorusReflection.cocharacter_ext`. The same pairing calculation applied to the reflection formula proves `word_reflection`.

## Comparing the root maps

`mapped_lift` sends the two subgroup root maps into the larger group. The torus square and the character and coroot identities transport both their equivariance and the rank-one relation. The differential of the positive map, multiplied by $c$, is the pinned simple vector because `Chart.Restricts.map_root` preserves the chosen root vectors.

If the positive tangent is $s e_d$, then $cs e_d=e_d$ forces $s=c^{-1}$ because $e_d$ is nonzero. `PinnedOrbit.linked_scale` gives the other tangent by identifying $s$ times it with the pinned negative tangent. The hypothesis that the Weyl group order is invertible supplies $2\ne 0$ at the simple root, as required in this argument.

`KostantGalois.eq_of_isTorusEquivariant'` now identifies the maps themselves with the pinned maps rescaled on the source by $c^{-1}$ and $c$. Evaluating the three factors gives $x_d(c^{-1})y_d(-c)x_d(c^{-1})$. The rank-one identity `rankOne_scaled_word` rewrites this as $d^\vee(c^{-1})\dot s_d$. Its scaling hypothesis follows from the positive weight and $\langle d,d^\vee\rangle=2$. Passing from `embed` for $C'$ to `embed` for $C$ conjugates this product by the image of $w$, as claimed.
