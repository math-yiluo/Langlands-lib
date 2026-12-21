# Parahoric averaging in a restricted chart

`InheritedAveragingStatement` is the form of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, Lemma 5.5, suitable for repeating the change of test in
Levi subgroups. It uses the individual orbital integrals and the
normalizations of `FacetAveraging`. The statement is given here without
its proof. The module proves its implication for `AveragingStatement`.

## Data and conclusion

`Inherited` keeps the data of `Realization` with the more general
normalization `Chart.NormalizedBy W`. The words may pertain to a larger
root system \(I\) containing the ambient roots \(R\). Thus a restriction
of a chart may retain the original vectors along every surviving root
line. As before, the position compact is the full fixer with the
prescribed residual action.

For the two fields, the difference of the orbital integral of the
residual average and that of the original test has a common expansion

\[
  J_M^G(z,\operatorname{rea}(\overline\varphi))
  -J_M^G(z,\operatorname{rea}(\varphi))
  =\sum_j c_j J_M^{L_j}(z,\operatorname{rea}(\varphi_j)),
  \qquad M\subseteq L_j\subsetneq G .
\]

The scalars, Levi roots, transports and finite tests with their positions
and depths are common. Their local realizations are fixed before
quantifying over the regular toral elements \(z\) in each field. The
model of each \(L_j\) now comes with `Chart.Base` at the original special
position \(v_0\), and its integral subgroup is the intersection with the
original compact. The Euclidean volumes on the relative flats use the
common invariant inner product.

The statement allows rational positions and depths. If the input pairs
\((v_0,0)\) and \((v,d)\) are `Transport.Admissible`, every correction
pair is admissible for the restricted transport. This last condition
preserves the prime-integral parameters used in Waldspurger's
construction. It is part of the conclusion under the two indicated
hypotheses.

## Reusing the data

The character action on the entire torus is unchanged by restriction.
`Transport.Restricts.bijective_eval` and `Transport.Restricts.integral_eq`
identify the two actions by function extensionality. The evaluation
map, the relative flat and the projected integral then agree by
definition. In particular `Inherited.Lower.inherited` combines the
restricted normalization, the smaller special model and the original
Levi \(M\) into the same kind of input. `Lower.value_inherited` identifies
the value with the integral computed in that input. An application of
averaging also needs a residual group and a full compact at the test
position.

`Realization.inherited` uses the identity restriction on a chart
normalized by its own words. Given expansions for those inherited
inputs, `Realization.At.expands_of_inherited` forgets the extra
special-point structure on the lower groups and retains their models.
The tests and both sides of the equality agree by definition.
`averaging_of_inherited` applies this argument to the two realizations
with the very same list of corrections.
