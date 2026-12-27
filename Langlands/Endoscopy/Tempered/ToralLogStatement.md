# The Lie chart of a strongly regular exponential

`Langlands.Endoscopy.Tempered.ToralLogStatement` is a local step in passing from group transfer to Lie transfer for the character expansion used in AGIKMS, Appendix D.4, pp. 188–189.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ an affine group over $F$ locally of finite type. If `IsLieExponential G x g` holds, $x$ is the unique rational Lie vector satisfying this condition for $g$.

Suppose also that $G$ is connected reductive, $K$ is any separable closure of $F$, and $i:T\to G$ is a maximal torus. `ChartRows.CentralizerAt K i g` says that the centralizer in $G(K)$ of the extension of $g$ is exactly $i(T(K))$. This holds if and only if $i$ represents the full Lie element centralizer of $x$.

Under this centralizer condition $x$ is regular in the sense of `LieKernel.Regular`, including the nonvanishing of its Lie discriminant. It has a rational torus Lie coordinate $v$ mapping to $x$ under $di$. For any rational point $t$ of $T$ mapping to $g$, $t$ is an exponential of $v$ in $T$.
