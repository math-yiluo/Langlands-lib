# Cancelling the obstruction before lifting

`similitudeFibreRationalApproximation` proves `SimilitudeFibreRationalApproximation` from `similitudeAdelicNormFibreCount`. It uses the variation underlying the obstruction calculation in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), pp. 288–291.

The localization kernel is finite and contains its identity. When the lift count is its order, take the element indexed by zero and choose a representative of that rational conjugacy class. This settles the ordinary assertion and the twisted assertion for a trivial obstruction.

For the remaining twisted classes, the order of the upper cocentre kernel divides two. A nonidentity obstruction rules out order one, so the order formula forces both the rank and the extension degree to be even. Apply `stabilizerVariation` with the inverse of the obstruction. The new class has trivial obstruction and agrees with the old one away from the stabilizing place. Lift the new class by the same positive count argument. Projection of the adelic conjugator gives the local agreement with this rational representative. Invariance of the stable and norm conditions under the respective conjugacies places the representatives in the asserted fibres.
