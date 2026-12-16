# Base change of a constant finite group and its actions

Let `b : T ⟶ S` be any morphism of schemes and let `G` be a finite group
in an independent universe. The comparison `groupIso b G` is an isomorphism
of group schemes from `group T G` to `(baseChange b).obj (group S G)`.
For any `Y` over `S`, `point_groupIso` sends the constant point labelled
`g` on the pullback of `Y` to the pullback of `point Y g`.

For an action `A : Action G f` on `f : X ⟶ S`, `A.pullbackAction b` acts
on the actual projection `pullback.snd f b`. Its translations are the images
of `A.translate g` under `Over.pullback b`. Functoriality gives both action
laws in the same order as before.

`A.pullbackAction_smul b` compares the internal action maps. On the left is
the internal action constructed from the pulled-back translations. On the
right, first apply the group comparison on the group factor and the identity
on the pulled-back `X`, then use `MonoidalActionMap.mappedModObj` for the
original internal action and the monoidal pullback functor. These morphisms
are equal, with no choice of a new model of the acted-on scheme.

## Construction and proof

This is a consequence of the coproduct calculation in
`Langlands.GroupScheme.ConstantFinite` and the Cartesian monoidal structure
of pullback. The two presentations `sectionsColimit T G` and
`componentsColimit (Over.mk b) G` have the same diagram of copies of `T`.
The unique comparison `schemeIso` respects their maps to `T` on each summand,
giving `spaceIso`. Its effect on a constant point is checked by composing
with both pullback projections. At the terminal object this also identifies
the image of the unit section, using the monoidal unit comparison.

To prove multiplication compatibility, restrict the diagram to two labels.
`Functor.Monoidal.lift_μ` identifies pairing the pulled-back sections, followed
by the tensor comparison, with pulling back their pairing. Both composites
therefore give the section with the product label. This constructs the
isomorphism in the category of group objects.

The same pairing identity on a label and an identity map shows that
extension from the summands commutes with pullback (`extend_pullback`).
Applying that equality to the translations proves the assertion for actions.
