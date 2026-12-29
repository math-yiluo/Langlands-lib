# Construction of the scaling character

`sl2Character` proves `Sl2CharacterStatement`. Write \(D_x\) for the
left-invariant extension of a derivation \(x\) at the counit \(\epsilon\).
On the coordinate algebra it contracts the second tensor factor of the
coproduct against \(x\).

For each \(b\), the translate span of \(\{b\}\) contains \(b\), is
finite-dimensional and is stable under all \(D_x\). The extension is a
Lie homomorphism, so the restrictions of \(D_z,D_f,D_h\) satisfy the
three operator relations in `integralSl2Weights`. Applying this result
and including the restricted eigenspaces into the full ones shows that
the integral weight spaces of \(D_h\) span \(B\). Their sum is direct
since distinct integers have distinct images in \(k\).

Define a linear functional \(\chi\) on this direct sum by
\(\chi(b)=t^n\epsilon(b)\) on weight \(n\). The unit has weight zero.
The Leibniz rule puts products of weights \(n,p\) in weight \(n+p\).
Using \(t\ne0\) and multiplicativity of the counit proves multiplicativity
on homogeneous elements. Induction on the two spans gives the assertion
for arbitrary elements.

For \([h,x]=mx\) and \(b\) of weight \(n\), the commutator identity puts
\(D_x b\) in weight \(n+m\). Contracting the **first** coproduct factor
against \(x\) instead gives an operator \(L_x\) commuting with \(D_h\),
so \(L_x b\) still has weight \(n\). Both contractions have counit
value \(x(b)\). Therefore
\[
 (\chi*x)(b)=\chi(D_x b)=t^{n+m}x(b)
             =t^m\chi(L_x b)=t^m(x*\chi)(b).
\]
Another induction on the span proves the convolution identity.
