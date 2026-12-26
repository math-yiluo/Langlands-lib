# Restricting ambient coordinates to the characteristic fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.2.2 (p. 41),
§4.2 (pp. 57–58) and §4.15 (pp. 84–85), uses the characteristic
condition both on the curve and on the discs. This module derives the
invariant fibre condition in `DiscSpringerEquivalence` when coordinates
are given on the ambient spaces.

## The scheme of fields

For any base change of the curve family, `originalField_injective` and
`originalField_range` characterize points of `HiggsFiber.fieldSpace`
by the equation $\chi(x)=a$. Projecting the pullback forgets the
characteristic equation. A solution of the equation lifts by its universal
property. The pullback adjunction then puts the lift over the new base.
`originalField_reference` computes this projection for the value required
at the puncture. The result is the field of the original pair evaluated
at `referencePoint`, since composing its lifted field with the inclusion
gives its field map.

## Coordinates on a disc

Fix group coordinates and a puncture point as in `DiscLoop.Coordinates`.
For each test over the disc `FieldChart` supplies bijections on ambient
field and base points. The field bijections are natural and equivariant
for the chosen group comparison. The two bijections intertwine the
characteristic maps and carry the parameter to the invariant of the
local reference. At the chosen puncture point the field of the original
pair goes to that reference. No naturality hypothesis on the base
bijections is needed.

Apply the field bijection to the universal point of the pulled-back
fixed field space and use adjunction to obtain `inclusion`.
Naturality computes this map on every test (`value`). It is monic by
injectivity of the field bijections and of `originalField`. The action
and reference formulas give `fields`, the comparison used for local
modifications. Finally, for an invariant local characteristic morphism,
`invariantFibre` proves the exact image condition. Given a local field
with the specified invariant, undo the field bijection. Injectivity of
the base bijection gives the original characteristic equation, hence a
lift by `originalField_range`. The converse uses `originalField_char`.
The construction assumes ambient coordinates and does not prove local
triviality of the twisted bundles.
