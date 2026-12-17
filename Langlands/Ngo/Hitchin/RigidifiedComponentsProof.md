# Forgetting the frame on geometric components

`Langlands.Ngo.Hitchin.rigidifiedComponents` proves
`RigidifiedComponentsStatement`. This set comparison relates the
rigidification in Ngô, *Le lemme fondamental pour les algèbres de Lie*
(Publ. Math. IHÉS 111, 2010), §4.5.7, to the geometric components used in
§5.5. We assume a smooth representation `E` of the framed functor and
geometric connectedness of the group at the mark.

Fix a geometric parameter $s$ over an algebraically closed field $K$.
Write $Y$ for the test curve over $K$, $H$ for the specialized group on
$Y$, and $E_s$ for the geometric fibre of the representing group scheme.
We first send an unframed torsor class to a component of $E_s$ by choosing
a frame. The key is to let the frame vary over a connected scheme, even
when the family of torsors has no chosen frame over its base.

## Comparing families and their fibres

For a $K$-scheme $S$, the definition of `PicardStep` uses families on
$S \times_K Y$. The representation uses the parameter on $S \times_B X$,
where $S$ maps to the parameter space through $s$. The cartesian square
`family_isPullback` gives `curveIso` between these curves. `viewFamily`
reindexes a family along this isomorphism and changes its group by the
canonical comparison for iterated pullbacks. `view_surj` gives essential
surjectivity by reindexing along the inverse and undoing the change of
group.

At a $K$-point of $S$, `curveIso_atPoint` identifies the two maps from
$Y$ by their pullback projections. `comparison_section` checks agreement
of the group comparisons along a section. Using compatibility of change
of group with pullback and composition, `sectionIso` and `view_iso` lift
this calculation to torsors. Thus `specializeIso` identifies the restriction
of the converted family with the fibre used by `picardFiber`.

## Varying the frame

Let $P$ be a torsor on the test curve over a connected $S$. Its pullback
to the mark is a torsor $W \to S$ for the pullback of the marked group
(`mark_connected`). This makes $W$ connected. Indeed, for a torsor under
a geometrically connected group $G$ the shear isomorphism
$G \times_S W \simeq W \times_S W$ respects the second projection.
So $W \to S$ becomes geometrically connected after base change by itself.
This property descends along that surjective map. The torsor map is open
by flatness and local finite presentation, so connectedness of $S$ gives
connectedness of $W$ (`torsor_connected`). Here the fppf torsor properties
suffice without a separate use of smoothness of $J$.

Over $W$ the pullback of $P$ has a tautological frame. Any framed
restriction of $P$, given an isomorphism of the underlying torsors,
determines a lift to $W$ by transporting the frame and projecting to $P$.
The lemma `framed_comp` compares the transported frame with the restriction
of the tautological frame by checking their projections to $P$. This proves
the lifting property `tautological` up to framed isomorphism.

The tautologically framed family determines a morphism $W \to E_s$.
By naturality and the classification of framed isomorphism classes,
the classifying points of any two framed fibres are images of their lifts.
Continuity and connectedness of $W$ place both in the same component
(`component_of_family`). Taking $S = \operatorname{Spec} K$ gives the
same conclusion for arbitrary frames on isomorphic underlying torsors
(`component_of_iso`).

For an individual torsor over $Y$, the frame torsor is surjective and
locally of finite type over $K$. Choosing a point of its space and then
a rational representative of that component gives a frame via
`framingEquiv`. The two cases of `component_step` prove invariance under
the generators of `PicardStep`, using `specializeIso` in the family case.
Hence `Quot.lift` defines `toComponent` on unframed classes, and
`toComponent_class` identifies its value with the component of **any**
framing of a representative.

## Recovering the unframed class

Smoothness of the representing group gives local finite type of $E_s$
over $K$, hence local Noetherianity. If two classifying points lie in
one component, `through_component` factors both through the connected
open subscheme of that component. Its map to the representing group
comes from a framed family by `point_surjective`. In `class_of_test` we
forget the frame and use `view_surj` to obtain a family in the sense of
`PicardStep`. Naturality, `point_eq_iff` and `specializeIso` identify its
two fibres up to isomorphism with the original underlying torsors. The
family relation now gives equality of their classes. Applied to chosen
framings, this proves injectivity of `toComponent`.

Finally `sectionComponent_surjective` supplies a $K$-point in each
component of $E_s$. Projecting it to the representing group and applying
`point_surjective` realizes that component by a framed object. Its
underlying class gives surjectivity of `toComponent`. Inverting the
resulting bijection and applying `toComponent_class` gives the required
equivalence and its compatibility with every framed object.
