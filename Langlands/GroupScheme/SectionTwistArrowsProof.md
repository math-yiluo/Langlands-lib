# Functoriality of the balanced twist over the invariant base

`sectionTwistArrows` proves `SectionTwistArrowsStatement`. This supplies
the varying-base arrow laws for the classifying stack action of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §2.2, p. 31.

Given an arrow $i:X\to Y$ of test schemes, restrict the balanced
presentation over $Y$ to $X$ using `SectionTorsorTwist.restrict`.
Its quotient map is the pullback of the original binary map, with the
product comparison inserted. Applying the pullback adjunction to an
equality of points and using `point_binary` identifies the required
arrow condition with `IsMap` into this restricted presentation. The
invariant parameter is preserved by restriction, so the unique arrow
exists by `sectionTorsorTwistMap` in the fibre at $X$.

The calculation of `along_id` uses that the identity comparison of
torsors projects to the original torsor. For `along_comp`, projection
after the composition comparison is the composite of the two projections.
Naturality of projection with respect to the intermediate arrow gives the
formula for evaluating the composite.

Apply the identity formula to both inputs and the output of a balanced
pair and cancel the identity comparison on the test. This recovers the
map condition in the fibre. For composition, precompose with the canonical
isomorphism between the two underlying test schemes. Apply the arrow
condition successively to the two presentations and then use `along_comp`
on each input. Pairing commutes with precomposition, giving the condition
for the composite arrow.
