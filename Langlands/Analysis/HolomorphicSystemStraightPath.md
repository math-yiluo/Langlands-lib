# Straight paths for holomorphic linear systems

Let \(U\subseteq\mathbb C^\iota\) be open and convex, fix \(a\in U\), and let
\(A_i\) be holomorphic operator-valued functions on \(U\). Pulling the system
\(\partial_i F=A_iF\) back along the segment from \(a\) to \(z\in U\) gives the
coefficient
\[
B_z(t)=\sum_i(z_i-a_i)A_i\bigl(a+t(z-a)\bigr),\qquad 0\le t\le 1.
\]
`straightSystemPath` is this continuous map of \(t\).

The chain rule gives the pointwise derivative in \(z\), with joint continuity
in \((z,t)\) following from analyticity of the \(A_i\) and their derivatives.
`differentiableOn_continuousFamily` upgrades this derivative to the supremum
norm. `differentiableOn_straightSystemEndpoint` composes that result with
`differentiable_linearPathSolution` and continuous linear evaluation at \(1\).
