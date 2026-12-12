# Differentiation of a translated profile

`Langlands.Analysis.translateProfile` sends a bounded continuous real
profile \(\phi\) and a continuous function \(q:Z\to\mathbb R\) to the
bounded function \(z\mapsto\phi(q(z)-t)\). If \(\phi'\) is bounded and
Lipschitz with constant \(K\), the derivative in \(t\) exists in the
supremum norm and is \(z\mapsto-\phi'(q(z)-t)\).

For a real base point \(x\) and increment \(h\), the proof subtracts the
linear part from \(s\mapsto\phi(x+sh)\) on \([0,1]\). The Lipschitz bound
controls the derivative of the remainder by \(K|h|^2\), uniformly in \(x\).
The mean-value estimate then gives a quadratic bound in the supremum norm
after taking \(x=q(z)-t\).

The module applies the result to Mathlib's `Real.smoothTransition`. Its
first derivative has compact support in \([0,1]\) because the transition
is constant on both exterior intervals. Its second derivative also has
compact support, so continuity gives the bound needed for the Lipschitz
estimate.
