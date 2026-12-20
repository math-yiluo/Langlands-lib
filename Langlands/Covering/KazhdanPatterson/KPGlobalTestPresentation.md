# Presenting a detected ordinary summand in local matrix coordinates

`kpGlobalTestPresentation` proves `KPGlobalTestPresentationStatement`. Let a tensor in rank $r+1$ over a number field with compact additive adelic quotient satisfy `HasNonzeroCuspidalGlobalTestTrace`. There is a cuspidal realization trivial on the split center with unitary central character and a small spectral presentation whose local components are irreducible and admissible. The same index has nonzero infinite operator trace at the original kernel. At every prescribed finite place the component has nonzero distribution on the original matrix test for some Haar measure. At every omitted place the realization has a nonzero local integral fixed vector.

## Proof

Apply `kpGlobalTestFactors` and choose a small spectral presentation from an irreducible admissible finite slice. At every finite place `kpLinearFactors_presented` gives a representation equivalence from the presented local action, in the local group-scheme chart, to the factor in the restricted trace formula.

At omitted places pull a nonzero vector in the one-dimensional fixed space back along this equivalence. The matrix chart carries the subgroup to the integral subgroup, and the inclusion of the presented component into the realization preserves the action. At prescribed places transport the distribution through the representation equivalence and then the chart, mapping the Haar measure at the same time. The two test pullbacks cancel. The unitary central character follows from triviality on the split center.
