# Descent for an operator preserving a lattice after iteration

The inverse Frobenius operator on the space of comparisons can preserve an
integral lattice after a positive number `r` of steps. To apply the Witt
semilinear fixed-generator theorem one needs a module carried onto itself
in one step.

`orbitSum V L r` sums the first `r` images of `L` under the semilinear map
`V`. If `V` carries `L` back onto itself after `r` steps, those images are
permuted cyclically, and the sum is carried onto itself. It is finite over
the Witt ring when `L` is finite. Thus `WittSemilinear.span_fixed` applies
to the restricted operator on the sum. Mapping the generators into the ambient
module shows that their span contains `L`. When `L` spans the ambient space
over the Witt fraction field, the fixed vectors span that space as well.

`Comparison.witt_fixed_span` applies this result to the inverse-semilinear
operator on the comparison space. Inverse Witt Frobenius preserves and
reflects integrality in the fraction field. The lattice from integral
comparison coordinates is finite and spans. The equality of the lattice
images under `Fʳ` and `π` makes it periodic by `Comparison.periodic`. Thus
fixed comparisons span over the Witt fraction field.
