# Reduction of the weighted count to the active geometric fibres

For a finite Hecke combination, call a label active if the combined
coefficient of its double coset is nonzero. The definition
`activeFixedFibre` specializes `fixedPointRegularFibre` to such a label,
using constancy of the combined coefficient to apply the regular support
hypothesis on the entire double coset.

`regularCount_of_fibreEquiv` derives both the finite support and the
normalized weighted equality of the regular covolume count under two
geometric assumptions for each active label.

* Its set of geometric fixed points is finite.
* For each index its fibre admits a bijection to `regularFibreParameters`,
  the product of the two Hasse kernels (ambient and relative) and the
  supported level orbits.

To see this, `regularTrace_of_fibreEquiv` gives the single-label formula
and the orbit finiteness needed by `term_sum_active`. The latter expands
the combined orbital summand over the active labels. On the geometric
side, `HeckeRelabel.trace_eq_of_mem` allows `sum_activeLabels` to remove
the cancelled double cosets before invoking any geometric assumptions.
All remaining orbital summands are supported in the finite union of the
individual supports. Restricting to this common finite set lets the
label sum and the sum over regular triple classes commute. This derives
the reduction from the orbit and fixed-point counts without any further
convergence hypothesis.
