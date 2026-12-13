# Adelic unit conjugacy in a splitting chart

`adelicSplittingMap` evaluates a full matrix chart on the adelic tensor
algebra. `isConj_adelic_of_splittingCharpoly` passes to the adeles of the
splitting field. Equality of characteristic polynomials with a separable
rational parameter gives an adelic matrix conjugator by
`adelicRationalConjugacyOrbit_eq_charpolyFiber`. The comparison
`numberFieldAdeleTensorEquiv` identifies the coefficient extension, and
`isConj_of_isConj_adelicExtendUnit` descends the conjugator.

`isConj_adelic_of_local_isConj` compares the characteristic polynomials
after every completion projection of the splitting field. Evaluation of a
pure tensor there is evaluation at the place below followed by the
completed field embedding. Thus the local unit conjugacy gives equality
of each projected polynomial. Its coefficients agree by extensionality
of the adeles.
