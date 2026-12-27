# Opposite induction in the matched component charts

Let `P` present the standard and opposite connected parabolics of `R` and
`Q` in a rational chart. Suppose that the common full Levi $M$ contains the
outside involution $\varepsilon$. Assume that the two terminal families
match the ambient and Levi rational charts. Write $D_G$ and $D_M$ for their
assembled signed terminal functors. This internal result compares the
component construction of AGIKMS, Appendix B, §§B.4–B.5 with the connected
comparison of Theorem B.2.3(5).

`matchedMate` gives a natural isomorphism for finite-length smooth $M$-modules
$$
  D_G(i_Q A) \simeq \chi_z \otimes i_R(D_M A),\qquad
  z = \operatorname{sgn}(a|_p).
$$
Here $a$ is the ambient permutation of simple roots and $p$ is `P.exterior`,
the complement of the conjugated Levi basis. The quotient character
$\chi_z$ has value $z$ at $\varepsilon$. The naturality includes full
coefficient maps, with no restriction on the ranks of the constituents or
the irreducibility of the restriction to the connected Levi.

Choose a lift of the longest representative by surjectivity of the
quotient map. Apply `assembledMate` to `matchedAction` for this lift.
The two root permutations agree by construction, `matchedStandard` supplies
compatibility at the standard parabolic and `chartAction_apply` identifies
the outside conjugation. The equivariance of the root embedding gives
`exterior_stable`.

`matchedAssignment` takes an equivalence $D_M A\simeq\delta\otimes Y$ for
any character of the component quotient. Applying `indAssignedIso` gives
`AssembledComparison` with target $i_R Y$ and character
$\chi_z\widetilde{\delta}$. For `matchedCenter` choose the correction of
`Z.levi a p` as $\delta$. Stability of $p$ permits the use of
`CenterRanks.comparisonCharacter_eq`, so the ambient correction is exactly
`Z.correction D` even if $z=-1$. This retains the same map on vectors and
makes the comparison available to `AssembledComparison.fullEndomorphisms`
and `AssembledComparison.centerImages`.
