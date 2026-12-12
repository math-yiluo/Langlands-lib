# Connected reductivity from a real similitude chart

`connectedReductive_similitude_of_signature` takes an actual signature chart at
one real embedding of the base field. It identifies the complexified algebra
with a pair of matrix algebras. The involution exchanges the two matrix factors
and applies the signature transpose. On each complex test scheme the first
matrix and the multiplier determine the second matrix by the similitude
equation. This comparison commutes with restriction of test schemes and
identifies the complexified group with the product of \(\mathrm{GL}_n\) and
\(\mathbf G_m\). Connected reductivity descends along both field extensions in
the complexification.

`connectedReductive_unitWeil` applies field-extension invariance of connected
reductivity followed by its preservation under finite separable Weil
restriction. Characteristic zero ensures separability. Both results use the
actual group schemes and apply to the similitude groups in
`SimilitudeStableBaseChangeGlobalDatum`.
