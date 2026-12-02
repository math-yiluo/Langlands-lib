# Localization and gluing of the equalizer

`Pinching.isPinchingOn_basicOpen` extends the equalizer for functions
from an affine open \(U\) to \(D(d)\) for \(d\) a function on \(U\).
Its hypotheses ensure affine preimages of \(U\) in the components and
along the nodes, and finite index sets for both. The preimages of
\(D(d)\) are the basic opens of the pullbacks of \(d\).

For existence, represent the localized component sections by fractions
with a common power of \(d\) as denominator. The branch values of the
numerators agree after localization. Multiplication by a further common
power of \(d\) makes them agree before localization. Apply the equalizer
on \(U\) and divide on \(D(d)\) by the total power. For uniqueness, clear
denominators for the two candidate functions and then multiply by a
common power so that equality on all component preimages holds before
localization. Injectivity on \(U\) and cancellation of the power of
\(d\) on \(D(d)\) give equality.

`Pinching.isPinching_of_basis` supplies the passage to arbitrary opens.
Pullback of sections is injective by local equality on the chosen
neighborhoods. The unique local lifts of a compatible component family
agree on overlaps by this injectivity and glue in the structure sheaf
of \(Y\). These lemmas implement the localization and sheaf steps in
transporting the nodal equalizer to a product over a field.
[Equalizer after base change](BaseChange.md)
