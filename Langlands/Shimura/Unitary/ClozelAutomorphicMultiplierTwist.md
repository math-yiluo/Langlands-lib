# The multiplier norm twist on automorphic forms

`clozelMultiplierTwistAutomorphicForms e` multiplies an automorphic
form by `|ν|^(e/2)`. The map is injective because the character
is unit-valued at every adelic point.

The character is trivial at rational points by the idelic product
formula. A finite level for the twisted form is obtained by
intersecting a finite level of the original form with the open
subgroup on which the finite character is trivial.
`smoothTranslation_clozelMultiplierTwistSmooth` expresses right
translation after the twist by the original right translation and a
scalar. The orbit span under the full archimedean centralizer
`D.archimedeanCentralizer C`, including the real scalars, lies in the
image of the original centralizer orbit span. This preserves
finiteness under the archimedean centralizer.

`clozelMultiplierEnvelopingShift` sends each Lie generator to its sum
with the scalar multiplier differential. That differential vanishes
on Lie brackets, so the universal property supplies an algebra map,
whose inverse uses the negative of the differential. The product
rule of `ClozelMultiplierNormSmooth` extends to the enveloping
action by generation from the Lie algebra. The shift preserves the
centre. Thus the central orbit span of the twisted form lies in the
image of the original central orbit span, proving central finiteness.
