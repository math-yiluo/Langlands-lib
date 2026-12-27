# A twisted Levi test for normalized induction

`TwistedLeviKernelStatement` derives the compact-model kernel and a Levi
test for the diagonal integral. It is a step towards the constant terms
in the descent formula of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. I, V.1.2, p. 471. The twisted action is
as in `TwistedInductionStatement`, with the compact-picture convention
of Waldspurger, *La formule des traces locale tordue*, §2.5 (3).

Use a real reductive group \(G\) in the Library's model, a parabolic pair
\(P\), a unitary Hilbert representation \(\sigma\) of `P.zeroLeviSubgroup`
and a complex split exponent \(\nu\). Let \(K\) be the maximal compact
subgroup with probability Haar measure \(dk\). Take a topological twisted
space for \(G\), a base point \(\delta\), a continuous unitary character
\(\omega\), and a unitary fibre operator \(U\) satisfying
`CompatibleInductionTwist` at \(\delta\). In particular the adjoint action
preserves \(K\) and the inducing subgroup, and \(U\) intertwines the
normalized inducing action with the prescribed character factor.

Choose Haar measures \(d m,d a,d n,d g\) on the Levi zero group, the split
slice, the nilradical subgroup and the ambient zero group respectively,
with the Borel measurable structures in the statement. There is a twisted
action on normalized induction with isometric operator \(\tau\) at
\(\delta\). There is a topological group automorphism
\(\theta=\operatorname{Ad}(\delta)|_K\) and a positive scalar \(c\) such
that \(dg\) is \(c\) times the pushforward under `P.inducingSliceCompactMul`
of the product of `P.leviSliceProductMeasure` for \(d m,d a\), then
\(d n\) and \(dk\).

For each continuous compactly supported test \(f\) on the ambient zero
group write \(D_f(k,l)\) for `P.inducedLeviKernel` and \(t_f(k,l)\) for
`P.inducedLeviTest`, with these measures and exponent. The latter
integrates over the split slice and the nilradical, using the factor
\(\exp((\nu+\rho)(H))\) of the ordinary compact model. Write \(e_M\)
for `P.zeroLeviZeroGroupEquiv`. Then
\[
 A_f(k,l)=\omega(l)^{-1}c D_f(k,\theta l)\circ U
\]
is a continuous kernel for the extension by zero of
\(I(f)\tau\), where \(I(f)\) is `P.compactSupportInductionAction` with
measure \(dg\). The function
\[
 F_f(m)=\int_K \omega(k)c\, t_f(k^{-1},\theta(k^{-1}))(e_M m)\,dk
\]
is continuous and compactly supported on the Levi zero group, and
\[
 \left(\int_K A_f(k,k)\,dk\right)x
    =\int F_f(m)\,\sigma(m)Ux\,dm.
\]
These identities concern continuous tests on the zero group. They leave
open smoothness of the averaged test, extension to the full group and
application of the intertwining weight.
