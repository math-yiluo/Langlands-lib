# Smooth Schwartz families in a finite sum of seminorms

`FiniteNormSchwartz` equips the Harish-Chandra Schwartz space with the
sum of a chosen finite set of seminorms. The set contains the
order-zero, exponent-zero seminorm, so the sum detects the zero
function. The linear evaluations obtained by applying the chosen
invariant words and their weights at each group point control this
norm. A common bound for these evaluations bounds every seminorm in the
sum.

For a jointly smooth family whose parameter derivative slices are
Schwartz and locally bounded in each seminorm, the commutation lemma in
`SchwartzFamilyParameterDerivatives` supplies the derivatives of the
weighted evaluations. Applying the given local bounds to finitely many
tuples from a parameter basis gives a uniform bound on their second
directional derivatives. `NormingEvaluationsTaylor` transfers the
resulting quadratic Taylor estimate to the finite-sum norm. The
resulting derivative is given by the next slice with one direction
inserted. Applying the same argument to all slices and using finite
dimensionality of the parameter space gives smoothness and identifies
the higher Fréchet derivatives of the order-zero slice.
