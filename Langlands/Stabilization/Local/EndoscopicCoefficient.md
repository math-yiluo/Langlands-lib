# The local endoscopic coefficient

`Langlands.Stabilization.Local.endoscopicCoefficient` is the coefficient
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.1, printed p. 1150, with the ambient twisted space denoted by
\(\tilde M\). For an elliptic datum \(M'\) write \(U=Z(\widehat M)^{\Gamma_F}\),
\(V=Z(\widehat M')^{\Gamma_F}\) and \(c(B)=|\pi_0(B)|\). The formula is
\[
 i(\tilde M,M')=
 |\det(1-\theta\mid\mathfrak a_M/\mathfrak a_{\tilde M})|^{-1}
 c(\operatorname{Aut}(M')/\widehat M')^{-1}
 c(U)c(V)^{-1}c(U^\circ\cap Z(\widehat M')).
\]

## The real determinant

`SplitCentreAction` uses a split component \(i:A_M\to M\) of the group
scheme and the automorphism of \(A_M\) intertwining \(i\) with the twist.
Postcomposition acts on \(X_*(A_M)\), with inverse given by postcomposition
with the inverse automorphism. The vector spaces of vol. 1, I.1.1, p. 3,
are the real cocharacter space of \(A_M\) and its fixed space. Indeed a
fixed cocharacter has image in the split part of the fixed centre, and
conversely cocharacters of that split part are fixed. Extension to the
reals preserves the kernel of \(1-\theta\).
`Coefficient.quotientDet` takes the real absolute determinant of the
induced map on this quotient. For the identity twist the quotient is
zero-dimensional and `determinant_ordinary` gives determinant one. This
factor is distinct from the transfer determinant on the Lie algebra of a
pinned torus in I.2.4.

## The dual factors

The other input is an elliptic `Endoscopy.Data.EndoscopicDatum` in a
matrix realization. In the formula one uses the datum for the given
ambient twisted group and cocycle. The function evaluates the expression
on these inputs and makes no assertion that arbitrary independent inputs
correspond. `Coefficient.fixedG` and `Coefficient.fixedH` take invariants
by centralizing the lifts in the two L-groups. `Coefficient.overlap` is
\(U^\circ\cap Z(\widehat M')\). `Coefficient.delta` computes the product
of the three central factors in rational numbers before casting to the
reals. Component counts use indices of topological identity components,
with the Library convention of zero for infinite index. The intended
component groups are finite.

The automorphism term counts components of `AutModDual`, as printed in
X.3.1. Vol. 1, I.4.17, p. 110, after (3), writes the corresponding
coefficient \(c(\tilde M,M')\) using an outer group and a central quotient.
The evaluation in terms of orbital volumes in I.4.17 (5), p. 112, uses
\(|\operatorname{Out}(M')|\). The definition here uses X.3.1 directly and
leaves this comparison separate. The local formula has no global
cohomological kernel ratio.
