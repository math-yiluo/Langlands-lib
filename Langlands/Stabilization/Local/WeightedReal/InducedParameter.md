# Infinitesimal parameters in a common induction picture

`InducedParameterStatement` supplies the central hypotheses of
`InducedDecayStatement` in an inner-type setting. This is a derived step
toward the two-variable estimate of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, V.1.2, pp. 470–471. Its
representation-theoretic input is the normalized induction formula in
`Langlands.RealReductive.InducedInfinitesimalCharacterStatement`.

Let \(G\) be of inner type and fix a parabolic pair \(P\) and a
Cartan subalgebra \(T\) of its zero Levi stable under the Cartan involution.
There is a Cartan \(H\) of \(G\) identified by addition with the sum of
the split part of \(P\) and \(T\). Both complexifications are split Cartans
in their respective complex Lie algebras. If the inducing Hilbert
representation has a specified infinitesimal character on its Harish-Chandra
module with parameter \(Λ_0\) on \(T_{\mathbb C}\), the action on the
Harish-Chandra module of `commonInduction` at every exponent \(ν\) has an
infinitesimal character with parameter \(Λ(Λ_0,ν)\) on \(H_{\mathbb C}\).
This is `ParabolicPair.inductionParameter`, extending the sum of the two
forms. The compact identification intertwines the actions, so the character
persists in the picture at zero.

For any complex seminorm \(q_0\) on the inducing Cartan dual there is one
complex seminorm \(q\) on the ambient Cartan dual satisfying
\[
  q(Λ(Λ_0,ν))=q_0(Λ_0)+\|ν\|
\]
for all parameters. The norm is that of `ParabolicPair.ComplexDual`.
This uses the two linear projections inverse to addition on its image.
For an injective real linear map \(j\) from a finite-dimensional real
normed space to the split dual with complex values, and \(d\ge0\), one
constant \(b>0\) works for all \(Λ_0,ν,v\) with
\(\|ν\|\le d(1+q_0(Λ_0))\), giving
\[
  1+q_0(Λ_0)+\|v\|\le b\bigl(1+q(Λ(Λ_0,ν+jv))\bigr).
\]
Indeed \(\|v\|\) is controlled by \(\|jv\|\), and the triangle inequality
bounds the latter by \(\|ν+jv\|+\|ν\|\). In particular the estimate is
uniform over all inducing representations with such parameters when the
size is measured by \(q_0\). It does not require the split exponent to be
imaginary.
