# Central representatives for the line twist over an arc

`LineArcCentreStatement` is a derived step in the comparison of the two Picard component groups in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73, and §5.5, p. 98. It gives central representatives with a formula that can be read on a sheet over a punctured disc.

The premises are `CentralFrameEvaluationStatement`, `Local.TwistedArcCentreStatement` and `Local.GeometricArcCentreStatement`. Fix a twisted Kostant pair in good characteristic with commutative centralizer, a cameral evaluation satisfying `IsCameralEvaluation`, and a group dilation over the given toral dilation. Use the line twist by \(M\). Take an outer torsor section \(s\) over \(P\).

The arc \(b\) in the twisted base is defined on \(\operatorname{Spec} R\) for an arbitrary commutative ring \(R\). Choose a line frame \(z\) there and a lift \(w\) to \(P\) over the ground scheme \(S\). An algebraically closed field \(F\) is given with a map from \(R\) and a map from the pinning field \(k\). The morphism \(\ell\colon\operatorname{Spec} R\to\operatorname{Spec} F\) is a retraction of the specified geometric point and induces the same map to \(\operatorname{Spec} k\) as \(b\).

Suppose the pulled-back group \(J\) on the arc is smooth and affine. There are sections of \(J\) indexed by homomorphisms \(\psi\colon L.X/Q(L)\to F^\times\) from the character lattice modulo the root lattice. Their reductions meet every rational component over \(F\).

For each such section and every affine test \(i\) of the arc, take any toral lift on the test and the restriction of \(w\) as outer lift. In this frame with the restricted line frame, `framedTop` on the section at \(m\in L.X\) is the unit pulled back from \(\psi([m])\) along \(\ell\circ i\). The frame uses the whole base as its open set. No extension of the toral lift over the arc is required.

The line frame identifies the two pullback groups. Compatibility with reduction transfers surjectivity on components, and naturality of the frame coordinates transfers the character identity from the untwisted evaluation.
