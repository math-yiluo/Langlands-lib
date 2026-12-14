# Leading entries after taking Hom from a finite test module

The matrix units `homCoefficientBasis` form a basis of the space of linear maps from a finite-dimensional source to a target of arbitrary dimension. On weight bases their weights are the target weights minus the source weights.

For different target indices the term obtained by precomposition with the source action has zero entry. The remaining entry is nonzero precisely when the two source indices agree and the target action has nonzero entry. This applies in both directions of the degree comparison.

`homCochainFrame` uses these matrix units with the quotient basis and its lifts. For finite-dimensional target weight spaces the Hom weight spaces are finite-dimensional by the weight space formula. The two results `hom_vanish_below` and `hom_vanish_above` therefore follow from the corresponding relative cochain criteria, assuming the weight shift and leading coefficient rule on the target alone.
