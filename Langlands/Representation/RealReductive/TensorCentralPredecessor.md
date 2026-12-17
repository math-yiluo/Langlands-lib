# The intermediate central character in downward translation

Write $p_\chi$ for the joint generalized central block of a Lie module.
`centralEigenvectors` is the ordinary simultaneous eigenspace. The center
commutes with the Lie action, so this subspace carries the restricted action
`centralEigenLieAction`. The distinction allows one to use the tensor spectrum
for scalar central action even when the module being translated has generalized
central characters.

## Projection on the first factor

Suppose $X$ is a $(\mathfrak g,K)$-module on which the center acts locally
finitely and $F$ is another $(\mathfrak g,K)$-module. Assume the group is of
inner type. If $\psi$ is the only possible character $\gamma$ occurring in
$X$ for which the tensor of its ordinary eigenspace with $F$ has a nonzero
$\chi$-block, `GKModule.translation_equivalent_of_unique_predecessor` gives
\[
   p_\chi(X\otimes F)\simeq p_\chi((p_\psi X)\otimes F).
\]
The map comes from the central projection in
`GeneralizedCentralCharacterProjection`. The inclusion gives a right inverse
after translation.

For injectivity, the kernel inside the $\chi$-block is stable under the
center acting on the first factor alone. The orbit of each tensor under that
action spans a finite-dimensional space. This follows by adding the bounds
for pure tensors. If the kernel were nonzero, simultaneous triangularization
on one such orbit span would produce a nonzero common eigenvector there.
In a basis of the second factor all its coefficients belong to the same
ordinary central eigenspace in $X$. As in
`GeneralizedCentralCharacterDecomposition`, a nonzero generalized eigenspace
ensures that these eigenvalues define an algebra character $\gamma$.
Inclusion of the ordinary eigenspace tensored with $F$ is injective and
reflects generalized central equations. Thus $\gamma=\psi$ by hypothesis.
Projection on the first factor then fixes the vector after reinclusion,
contradicting membership in the kernel.

## Compact Cartan application

For a compact Cartan with positive system $\Delta$, write $\chi_\eta$ for
the central character of parameter $\eta$. Suppose $\lambda$ is imaginary
and dominant. If the spectrum of $X$ consists of characters at
$\lambda+\mu$ plus sums of positive roots and the finite-dimensional $F$
has weights at $-\mu$ plus such sums, the only possible predecessor of
$\chi_\lambda$ is $\chi_{\lambda+\mu}$. Indeed, apply
`hasPositiveRootShiftSpectrum_of_centralAction` to the ordinary eigenspace
of a predecessor. Concatenate the two lists of positive roots. Equality of
the final trace Casimir values forces the combined list to be empty by
`eq_nil_of_traceCasimir_eq_of_add_sum_positive`.

In particular `GKModule.translation_translation_equivalent` starts with an
admissible $X$ of scalar character $\chi_{\lambda+\mu+\nu}$ and finite
factors $E,F$ with positive-root shift weights based at $-\nu,-\mu$.
Admissibility gives local finiteness of the center on $X\otimes E$, and
the same spectrum theorem supplies the first list of roots. Consequently
\[
  p_{\chi_\lambda}(p_{\chi_{\lambda+\mu}}(X\otimes E)\otimes F)
  \simeq p_{\chi_\lambda}((X\otimes E)\otimes F).
\]
This proof allows a singular intermediate parameter and retains the full
product of the two finite factors.
