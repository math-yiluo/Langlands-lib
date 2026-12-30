# Central height of a lift

These lemmas relate `Chart.Lifts` from `FacetHeckeFormula` to the central
height condition of the same module. They follow from the chart definition
of motion and the projection identity `Chart.eval_projection`.

`Chart.eval_flatHeight` first realizes a rational direction in the flat for
the empty root set. The descent equations extend from integral characters
to the rational character space by induction on tensors. Projection to the
Levi flat preserves evaluation on rational characters of that Levi.
Evaluating the original real cocharacter on the restriction of the character
gives the claimed rational pairing viewed in the reals.

For `Chart.Lifts.valuationHeight_eq_flatHeight`, the displacement at a
position is a rational direction by `Chart.Realizes.iwahoriWeyl_displacement`.
Apply the preceding projection identity with the whole root system and the
identity restriction of the transport. The remaining character pairing is
exactly the height equation of `Chart.Carries`.
