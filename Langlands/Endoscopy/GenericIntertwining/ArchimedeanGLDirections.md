# Complete linear flags with the signed Tits representatives

`glRealDirections` and `glComplexDirections` realize `LinearDirections` in every dimension on the complete upper flags of the real and complex general linear groups. The lifts are definitionally `glRealTitsLift` and `glComplexTitsLift`. This verifies the root and representative inputs for the type A gallery argument in the split reduction of AGIKMS, Theorem 1.8.1, §§1.7 and 2.1–2.3.

All permutations are based for the singleton partition. The signs and permutation matrix give a unitary representative, hence a compact lift. The identity and the left ascent rule follow from length additivity of `titsLift`. For the latter, the inverse of the longer permutation has a right descent at the exchanged pair, so `permutationInversionCount_mul_simpleReflection` gives exactly the required inversion count.

`tits_diagonal` applies the adjoint action to the pulled back split matrix. At the nonzero entry in column $i$ of the lift, the intertwining equation identifies the pulled back diagonal entry at $i$ with the original entry at $p(i)$. Thus positivity of the normalized entry difference at this lift is $p(i)<p(j)$. The remaining direction axioms follow from the matrix root calculation in `ArchimedeanFlagRoots`.

`LinearDirections.positions` now reduces the position hypothesis for either group to one generic base position and the signed rank one position at each adjacent Tits lift. This calculation concerns the lifts and the root order. It does not construct the Whittaker character or the inner rank one homomorphisms.
