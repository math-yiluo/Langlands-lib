# A scheme of changes of cocycle representatives

Fix a reference [component](../Frame.md) \(A\) in characteristic zero
and two cocycles \(p,q\) in its simply connected group. Given
[pure charts](../../../Endoscopy/MW/PureFrame.md) \(C,D\) for them,
`Transport.nonempty` constructs a smooth, affine, geometrically connected
scheme \(X\) over the ground field. For a map \(a:T\to\operatorname{Spec}\bar F\),
`coord` identifies \(X(T)\) with \(A_{\mathrm{sc}}(T)\). Its transition
law is

\[
 t_a(x)\, a^*p_\sigma
    = a^*q_\sigma\, t_{a\sigma}(x).
\]

In particular the coordinates of a rational point give a
[change of representative](PureFamilyChange.md) from \(p\) to \(q\).
The scheme need not have a rational point.

The construction uses the relative cocycle \(r\) in the cover of
the component of \(D\). In the coordinates of \(D\), its values are
\(p_\sigma q_\sigma^{-1}\). The translation law for
[pure frames](../../../Endoscopy/MW/PureFrameProof.md) proves the
cocycle identity. [Finite recovery](PureFamilyChart.md) realizes \(r\)
by a scheme cocycle, which we refine to the closure.
Take its [left torsor](../../../GroupScheme/CocycleTorsor.md) with
distinguished geometric point \(u\) satisfying \(r_\sigma\cdot\sigma u=u\).
The torsor construction supplies affineness and smoothness, and
[geometric connectedness](../../../GroupScheme/Reductive/AlmostAllPlacesTorsorPoints.md)
follows from that of the acting group.

Write \(x=m_a\cdot a^*u\). Simple transitivity gives a natural
bijection \(x\mapsto m_a\) with \(m_{a\sigma}=m_a\,a^*r_\sigma\).
Applying the chart of \(D\) on covers defines \(t_a\).
Its inner transition law, combined with the formula for \(r_\sigma\),
gives the displayed identity.
