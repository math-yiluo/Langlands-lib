# The product formula for Kottwitz signs

`Langlands.GroupScheme.kottwitzSignProductFormula` proves
`KottwitzSignProductFormulaStatement`. For the connected reductive group
and the specified local quasi-split inner models, only finitely many
finite places have nontrivial rank sign. The product of all finite-place
signs times the product of the real-place signs is one. The conventions
are those of `KottwitzSignProductFormulaStatement`, which relates them to
Kottwitz's product formula (1983, Proposition, p. 297).

The Lean proof compares the signs using quadratic forms and Hilbert
reciprocity. Its local geometric input is `kottwitzKillingDecomposition`,
obtained by applying `kottwitzKillingCoversReduction` to
`kottwitzKillingCovers`. The reduction passes to matched cocharacter
centralizers and then to the simply connected covers of their derived
groups. The comparison on those covers accounts for the rank difference,
while the common central part and the paired nonzero weights allow the
comparison of the **full** ambient Killing forms. The resulting trace
decomposition has index congruent to the difference of split ranks modulo
two.

`kottwitzKillingDecompositionReduction` passes to filled negative Killing
diagonals, giving weight one to the radical coordinates. It preserves the
index. `kottwitzTraceReduction` converts the trace decomposition into a
stable isometry using binary norms. The number of added norm pairs has
the same parity as the index. `kottwitzRankSignNormReduction` uses the
Weil index comparison to recover the rank sign from the local quadratic
invariants, treating a quasi-split group by identical diagonals.
`kottwitzRankSignLocalReduction` passes from local choices of diagonals to
the relative Hilbert sign at a finite place.

Finally `kottwitzSignHilbertReduction` uses one global quasi-split model
and a pair of global Killing diagonals. Isomorphism of the localized model
with each specified local model allows the same diagonals to be used
throughout. The finite-place comparison just proved and the real-place
calculation by positive inertia give the relative Hilbert signs of this
pair. `KottwitzHilbert.product` supplies both finite support and the
product identity by quadratic Hilbert reciprocity.
