# Filtration in a slot of an ordered product

`productSlotFiltration` applies `FiniteTensor.externalSlotFiltration` with
all other tensor factors fixed. It then uses `Induction.valueFiltration`
to filter the normalized induced product by the subspaces of functions
taking values in each tensor step, after inflation and the half-modulus
twist. `nonempty_valueQuotient_equiv_induced` identifies each graded piece
with the normalized induction of the corresponding tensor quotient.
Surjectivity of the induced quotient map follows from
`Induction.smoothInductionSurjectivity`.

`exists_injective_productSlotFiltration_graded` lifts an injection from
the block quotient and equivalences at the other factors through
`FiniteTensor.externalSlotFiltrationGradedMap_injective`. Normalized
induction preserves this injection, which is composed with the graded
equivalence. The construction implements the exactness step used to
pass from the pair to the full product in Zelevinsky's §6.7, using
normalized induction as in §1.1(a).
