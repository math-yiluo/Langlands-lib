# Comparing group and Lie algebra Haar measures at the identity

Let $G$ be connected reductive over a characteristic-zero nonarchimedean local field $F$. Fix any Haar measure $dg$ on $G(F)$ and any additive Haar measure $dX$ on $\mathfrak g(F)$. `AmbientExponentialExistsStatement` asserts there is a unique positive real $a$ such that, in some open neighborhood of zero, the exponential is single-valued and
$$
dg(\exp W)=a\,dX(W)
$$
for every open neighborhood $W$ of zero contained in it. Here [`AmbientExponential`](Analysis.md) uses the graph characterized by the matrix exponential series in every algebraic representation. The scalar is unique even when the neighborhoods for two proposed scalars differ.

## Origin

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46, uses compatible measures in the exponential chart. The statement separates out the positive scalar for independently fixed measures. Locally, the absolute value of the Jacobian in an analytic chart with invertible derivative is constant after shrinking. A common compact open neighborhood has positive finite additive mass, so it detects the scalar. In the Fourier normalization $dX$ is the self-dual measure.
