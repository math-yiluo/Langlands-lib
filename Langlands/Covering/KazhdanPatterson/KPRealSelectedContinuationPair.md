# Opposite selected integrals at a real place

`kpRealSelectedContinuationPair` applies to the restriction $\varphi$ of a continuous, archimedean smooth adelic function whose flat family satisfies the induced law. The hypothesis on each lifted rotation through a point with compact real component is `KPRealAngleAmplitude` for the degree and the parity of the real root character. The two indices are adjacent. The chosen local representative projects to the inverse simple permutation in the real model.

Write $z(\nu)=n(\nu_i-\nu_j)$ and let $\beta$ be the real part of the exponent of the real root character. The forward value $F$ is holomorphic for $-1<\beta+\Re z$. On the half-space $0<\beta+\Re z$, the selected kernel is measurable and integrable and its integral $I$ satisfies
$$Q(z+1)F=Q(z)I$$
at the corresponding local point, with $Q$ the real completion denominator. For $-1<\beta+\Re z(\nu)<1$, put $\nu'=w\nu$ and let $H$ denote the local height character. Starting from $H_{\nu'}^{-1} F(\nu)$, the inverse representative gives a continuation $F'$ with the analogous properties for $-\beta$ and the inverse character. For every local point $y$,
$$ F'(\nu',y)=n H_\nu(y)\varphi(y). $$

This is a coordinate consequence of `kpRealQuarterTurnFlatInverse`. The proof obtains a lifted rotation, root and positive coroot from `kpAdelicRealAngleChart`. The root agrees with the selected lift by `kpRealSimpleRootLift_eq_of_block` and `kpRealSimpleRootLift_eq_selected`. At angle $\pi/2$ the rotation projects to the block quarter turn. Rewriting the flat family by its height identifies the forward kernel with the quarter-turn kernel. `kpRealSelectedQuarterTurn` transfers the continuations to the selected Haar coordinate and to the chosen representatives. The transposition interchanges the two parameter entries, so the opposite quarter-turn formula applies with the reverse height ratio. Evaluating its inverse identity at the embedded local point gives the displayed equality.
