# Comparison along nonprincipal branches

`UnramifiedLeviSystem.BranchComparison` implements a finite comparison
of the recursion trees for the stable weighted function of STF I, §8,
as defined in `UnramifiedLeviTransfer`. It uses the one-place arithmetic
models of `ArithmeticBranchTransport`. A pair of inactive entries needs
no further data. At two quasi-split unramified entries, compare the
ordinary terms by `OrdinaryTransport` and the embedded groups and
semisimple lists by `CosetTransport`. Recurse on the labels supplied by
the two arithmetic rows, for all pairs of nonprincipal extensions for
which the transported representative lies in the second coset.

`OrdinaryTransport.other_iff` proves that this test picks out precisely
the graph of the induced bijection on nonprincipal indices. The principal
model's label equality identifies the target entry of its row with the
recursive branch. These two facts construct `BranchComparison.arithmetic`,
an `ArithmeticMatching`. Its underlying `Matching` gives equality of the
stable functions, by the induction in `OnePlaceExtensionClasses`.

If the source Levi has central image in the sense of
`ArithmeticRow.Inclusion.CentralImage`, uniqueness of extension marks
leaves no recursive comparison. For a diagonal comparison on a set
closed under active branches, `diagonal` only requires a principal model
at each active entry in that set. Use identity maps on the classes and
matrix groups, so that a paired branch has identical indices. The
strict decrease `dimension_lt` justifies induction.

`Enumeration.outer_of_comparison` gives the generator tests in
`ArithmeticExtensionGenerators` from branch comparisons at an unramified
Levi datum. If the datum ramifies at the added place, the ramification
law in `AddedModel` and `target_ramified` make both targets inactive for
every pair of extension indices. `StableValues.coordinate` applies the
same arithmetic matching to a proper Levi parameter in
`PrincipalFlagParameters`.
