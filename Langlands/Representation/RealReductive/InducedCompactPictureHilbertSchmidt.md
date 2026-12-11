# Hilbert–Schmidt integrated action in the compact picture

Let \(P\) be a parabolic pair, \(\delta\) a Hilbert representation of its
zero Levi subgroup, and \(\nu\) an induction parameter.
`compactSupportInductionAction` integrates the normalized induced
representation on the zero group against a continuous compactly supported
function \(f\).

For finite-dimensional \(\delta\), write \(J\) for the inclusion of the
induced Hilbert space in \(L^2(K,\mathcal H_\delta)\). The compact-picture
kernel \(B_f\) gives an operator \(A_f\) on this whole \(L^2\) space. The
intertwining identity is
\[
  J T_f = c A_f J,
\]
where \(T_f\) is the integrated action and \(c>0\) is the Haar disintegration
scalar. The same \(c\) works for all \(f\) with the chosen measures.

The proof applies `toLp_integratedInductionCompactProfile` and the
compact-picture kernel formula to a smooth induced vector. The
almost-everywhere formula for `finiteDimensionalKernelOperator` lets one
compare the two sides as \(L^2\) classes. The smooth induced vectors are
dense and both operators are bounded, so the equality holds throughout the
induced Hilbert space. Composing with orthogonal projection expresses
\(T_f\) as a scalar multiple of the compression of \(A_f\). The
Hilbert–Schmidt property of \(A_f\) and the ideal laws give the same property
for \(T_f\).

`exists_pos_map_and_comp_compactSupportInductionAction` records the forward
Haar pushforward alongside the operator equality, with the same \(c\) in
both identities.
