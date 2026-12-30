# Descent of the untwisted level conjugator

`Langlands.Stabilization.untwistedLevelConjugacy` proves
[`UntwistedLevelConjugacyStatement`](UntwistedLevelConjugacy.md).
Let \(G\) be the group of the space over a field \(k\) of characteristic
zero, and let \(p:G\to A\) be the given adjoint quotient. For any
\(U,U'\subseteq G(k)\), take a geometric conjugator \(g\) witnessing
[`AdjointConjugate`](../Descent/ParameterReduction.md). The rational
conjugator we construct is the inverse of the point obtained by descending
\(p(g)\). This only requires a lift of that point over \(\bar k\).

## Descent of the image

`descendImage` works over a Galois extension \(L/k\) with \(L\) infinite.
By `adjointQuotientBaseChangeStatement`, the base change \(p_L\) is an
adjoint quotient. Its source is connected reductive, so
`infiniteFieldCenterComparison` identifies the abstract center of \(G(L)\)
with the \(L\)-points of the scheme center. Thus each discrepancy
\(g\sigma(g)^{-1}\) lies in the kernel of \(p_L\) by
`IsAdjointQuotient.mem_center_iff_comp_eq_one`. It follows that
\[
  p_L(g)=p_L(\sigma(g))=\sigma(p_L(g)).
\]
The second equality uses naturality on coefficient points after applying
`baseChangeCoeffEquiv`. Since \(A\) is affine,
`GaloisPoint.mem_range_extend_iff_algebraic` supplies a point \(m\in A(k)\)
with this image. The comparison `rationalExtend_eq_baseChangeBasePoint`
identifies its extension with the pullback of the rational section.

## Direction of conjugation and equality of sets

Write \(i:G(k)\to G(L)\) for extension of points. The inner action of a
lifted point \(p(h)\) sends \(y\) to \(hyh^{-1}\) by
`IsAdjointQuotient.innerAction_act_lift`. In `act_inverse`, naturality of
the action and the lift \(g^{-1}\) of the extension of \(m^{-1}\) give
\[
  i(m^{-1}\cdot x)=g^{-1}i(x)g.
\]

Now take \(L=\bar k\), which is infinite and Galois over \(k\) in
characteristic zero. The identity twist stays the identity after base
change. Consequently the right side is `TwistedSpace.conj` by \(g\)
applied to \(i(x)\). Taking images of \(U\) and using the set equality
in `AdjointConjugate` yields \(i(m^{-1}\cdot U)=i(U')\).
The lemma `extend_inj` transports `GaloisPoint.extend_injective` through
the coefficient equivalences for the affine group \(G\). Thus \(i\) is
injective, and `Set.image_injective` gives \(m^{-1}\cdot U=U'\).
