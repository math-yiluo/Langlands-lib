# Transporter naturality of the Harris CM cochain comparison

Let `b : V ⟶ U` be a transporter in the small-level category and let `a`
be its element in the ordinary finite adelic group. Translation on level-fixed
forms sends `f` to the form with value `f(x, g a)` at `(x, g)`.
`cmHarrisLevelTensorTranslate` tensors this translation with the identity on
the coefficient character space. `cmHarrisLevelUnitaryTensorTranslate`
restricts the resulting intertwiner to the norm-one Harish-Chandra pair.

Assume every real Harris similitude has positive multiplier (`hpos`).
The rank alternative in the Matsushima occurrence statement implies this
condition by `harrisMultiplier_pos_of_rank`.
`cmHarrisFormSectionsPullback` is the pullback on the complexes of global
equivariant forms.

`cmHarrisCochainCohomologyMap_naturality` identifies this translation on
relative cohomology with the pullback on cohomology of global equivariant
forms. The proof checks on a pure tensor that evaluation after translation
at `(x, g)` equals evaluation at `(x, g a)`. Tensor-product extensionality
extends the identity to all cochain values. On the ball cover this is
precisely the precomposition defining `cmHarrisFormComplexPullback`. For a
relative cocycle the two images therefore agree after inclusion into the
degree term of the target complex. The cycle inclusion is a monomorphism,
and naturality of the projection from cycles to homology gives the claimed
identity on relative cohomology classes.

This is the transporter compatibility of the relative-cochain construction of
equivariant forms, as in Borel and Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, VII.5.1–5.2. The
finite-adelic transport here uses the ball model of the Harris–Taylor tower
and the pullback in `HarrisTaylorCMDeRhamNaturality`.
