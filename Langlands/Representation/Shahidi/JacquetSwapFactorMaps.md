# Factor identifications for adjacent swaps of three blocks

For three smooth representations \(A,B,C\), the two inner slots of \((AB)C\)
give the normalized product of \(A,B\) and the representation \(C\).
In \(A(BC)\) they give \(A\) and the normalized product of \(B,C\).
`leftNestedFactorEquiv` and `rightNestedFactorEquiv` implement these
identifications with the factors recovered from the ordered three-block family.
They use `orderedInnerEquiv` to transport each inner shape and family, followed
by `pairSmoothFamilyProductEquiv` on the merged pair and `oneBlockInductionEquiv`
on the singleton.

`leftNestedToFlat_eq_withFactors` and `rightNestedToFlat_eq_withFactors` identify
the corresponding instances of `orderedNestedToFlatWithFactors` with
`leftNestedToFlat` and `rightNestedToFlat`. Both maps use the same pair and singleton equivalences in the ordered flattening. This identifies the section maps used in ordered
induction in stages with the section maps used to compare nested Jacquet
integrals.
