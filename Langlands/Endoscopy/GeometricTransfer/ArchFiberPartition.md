# Local coefficients and distributions over a finite parameter set

This module applies the localization of `ArchGermPartition` to the finite
unions of supports occurring in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.2 and I.5.7.

`TestStages.fiberPartition` takes a finite set of values in a Hausdorff
parameter space. The hypotheses require cutoffs for the full set and
for each single value. The relevant filters are the pullbacks along
the parameter of the orbital indices. The neighborhood filter of the
finite set is the supremum of the point filters, and this equality
persists under pullback. The pulled back point filters are pairwise
disjoint and hence admit simultaneous disjoint neighborhoods. The
stage and finality hypotheses give continuous selectors for these
neighborhoods by `TestStages.partition`.

Two consequences apply to any such finite germ partition.

* `GermPartition.coefficients` presents the joint localization by
  a closed subspace of coefficient arrays, given such a presentation
  on each piece. It composes the topological product decomposition
  with the closed embedding of `JetModel.product`. The index is the
  disjoint union of the individual indices. `coefficients_read`
  evaluates each coordinate on the same global test.
* `GermPartition.sumEquiv` identifies the tuple of supported continuous
  distributions with its sum on the joint support. The inverse takes
  each component by precomposing with the corresponding selector.
  These formulas follow by transporting forms through `supportedEquiv`
  and using the identities for restriction and insertion on localized
  tests. This argument does not require coefficient presentations.

For the empty parameter set the product of localized quotients and
the space of supported distributions are both zero.
