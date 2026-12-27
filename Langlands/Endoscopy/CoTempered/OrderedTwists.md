# Unramified deformations of the opposite induction

`Langlands.Endoscopy.CoTempered.OrderedTwistsStatement` concerns a
nonarchimedean local field, a locally compact nonarchimedean group with
a rational realization, and `OppositeParabolicData` for that realization.
Write \(\bar P=M\bar U\) for the opposite parabolic. Use the unramified
characters of the rational Levi in the reversed chamber. Negating the
simple roots of the given face preserves the Levi by `levi_oppositeIndex`,
so the chart pulls each such character \(\chi\) back to a character
\(\chi_M\) of the actual subgroup \(M\).

The parameter group with its ordinary topology is first countable. For
every compact open subgroup \(K\), every \(\chi_M\) is trivial on the
projection of \(\bar P\cap K\) to \(M\). For every irreducible admissible
smooth representation \(X\) of \(M\) in the indicated universe, the set
of \(\chi\) for which the normalized induction
\[
  i_{\bar P}^G(\chi_M\otimes X)
\]
is irreducible is dense in the parameter group.

This is an internal step in the deformation argument for AGIKMS
Proposition B.3.2. The rational character coordinates give first
countability. Compact triviality comes from the continuous rational norm
characters. Reversing the chamber allows the same-Levi generic induction
theorem to be used with the identity conjugation, and the principal open
it supplies is dense by `dense_leviUnramifiedPrincipalOpen`. The density
claim leaves open reducibility at the trivial character.
