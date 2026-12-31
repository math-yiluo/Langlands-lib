# Comparing the displayed character products

`sliceTransfer` uses `SliceFactorsStatement` to choose a separated
presentation of each generator with the prescribed Haar factors. The
archimedean functions in this choice include the global scalar.

On an elliptic slice `SliceBoundsStatement` gives compact support and left
invariance under an open subgroup for each displayed finite factor, using
nonvanishing of the generator. For a point $a$, the set of $b$ with
$ba^{-1}$ in that subgroup is a neighbourhood of $a$. On it left invariance
gives equality of the values at $b$ and $a$. Thus the chosen functions
define Schwartz–Bruhat tests with exactly the required underlying values.

Use the matching lift for these tests. `EllipticData.Values.weighted_eq`
evaluates its weighted sum, while `HeckeLevi.remainder_eq_zero` applies to
the empty selection. In the component projection compare the products term
by term. At infinity use equality of the original and completed actions. At
a displayed finite place use `LocalModels.Completes` on the constructed test
and precisely the local measure of the separated presentation.

On a proper slice choose the lift from the two expansions and apply
`ProperExpansions.cancel` with descent and the balanced local factors.
The weighted sum is the proper contribution. The remaining projection is
zero because the finite type of ambient copies is empty.
