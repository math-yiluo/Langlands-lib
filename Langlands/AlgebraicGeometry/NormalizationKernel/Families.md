# Evaluation and detection on affine parameter schemes

These lemmas extend the comparison for framed lines from affine parameters
to general ones in `NormalizationKernelStatement`.

`pull_tensor` uses local frames for the two factors. Pulling back their
product gives the product of the two pulled-back representatives. Sheaf
separatedness and `NormalizationUnits.matches_iso` turn this calculation
into an isomorphism. `value_comp` uses the composition isomorphism for
rigidified pullback to identify successive evaluations.

For an open immersion of parameter schemes, `change_range` uses the
pullback square to cover the preimage of the parameter open. On an open
of the curve product lying above it, the maps on functions of both the
curve and the normalization are isomorphisms. `reflect_class` uses these
maps to transport the descended ratio of two local representatives back
from the smaller parameter scheme. Hence their quotient classes agree
on this open. In `iso_of_tests` one takes an affine neighborhood of each
parameter point and applies this argument locally, then uses separatedness
of the sheaf of quotient classes and the classification of framed lines.
