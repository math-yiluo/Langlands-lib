# Pullback proof for stabilizers over a section

`Langlands.GroupScheme.ActionStabilizer.sectionOrbitStabilizer` proves
`SectionOrbitStabilizerStatement`. Ngô describes the regular centralizer
as $J=\epsilon^*I$ after Lemma 2.1.1 in *Le lemme fondamental pour les
algèbres de Lie*, §2.1, p. 30. The theorem gives a general criterion for
smoothness of such a pullback. It assumes smoothness of the orbit map
for this implication.

Write $a(g,c)=g\epsilon(c)$ for `sectionOrbit`. Invariance of $\chi$
and the section equation give $\chi a=\operatorname{pr}_2$ in
`sectionOrbit_comp`. The stabilizer equation makes the proposed square
commute by `sectionStabIncl_comp`.

`isPullback_sectionStabIncl` constructs the universal lift in the category
of schemes over $S$. A cone on $a$ and $\epsilon$ gives maps $(g,c)$
and $c'$ from a common test scheme with $a(g,c)=\epsilon(c')$.
Composing with $\chi$ gives $c=c'$. By naturality of the action,
$g$ fixes $\epsilon(c')$. Thus `stabLift` supplies a map to the universal
stabilizer, which pairs with $c'$ to give the lift to its pullback. The
projections recover $(g,c)$ and $c'$. For uniqueness, these projections
determine both the group element and the point in the action space, which
determine the map into the stabilizer by `stab_hom_ext`.

`smooth_sectionStabilizer` forgets the map to $S$. The square remains a
pullback, so smoothness of $a$ gives smoothness of its base change along
$\epsilon$. The comparison isomorphism with the pullback formed directly
in schemes identifies this last projection with the structure morphism of
the base changed group scheme.
