# Positive rescaling of root valuations

Kaletha–Prasad §7.9 extends the base valuation to the larger field. If the
two field orders are separately integer-normalized, the order on the
extension acquires a factor equal to the ramification index. The development
here compares apartment classes under a positive scalar change of order.

`RootFunctionFamily.rescale` multiplies each finite root value by the scalar
and preserves infinity. Multiplication by a positive scalar preserves
addition and reflects inequalities on the extended real values used here.
The filtration with rescaled depth `c * r` is the original filtration at
depth `r`. This identity and additivity transport axioms V 0 through V 5 of
KP Definition 6.1.2. The compatibility on the split torus follows by scaling
the field order in the conjugation formula.

`KPApartmentData.rescale` takes the image of the apartment class under this
map. Translation by a real cocharacter `w` becomes translation by `c • w`.
The normalizer and Galois actions commute with rescaling because they act on
the root indices and rational point arguments. Each depth-zero filtration
is preserved, so the sharp fixer of a singleton agrees with the original
sharp fixer.

The source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
See Definition 6.1.2 (printed p. 199), Lemma 6.1.6 (printed p. 200) for the
translation formula, and §7.9 (printed pp. 273–275) for the field-order
convention.
