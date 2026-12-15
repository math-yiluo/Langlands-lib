# Testing total positivity by a rational functional

Let $E$ be a totally real number field. `positive_of_sq_test` proves that
$c\in E^\times$ is totally positive if a rational linear functional $l$ on
$E$ satisfies $l(x^2)>0$ and $l(cx^2)\ge 0$ for every nonzero $x\in E$.

The proof uses the trace representative $a$ of $l$ from
`Langlands.Algebra.ProductFieldModuleRank`. The first inequality at $1$
excludes $a=0$. For either $b=a$ or $b=ac$, the trace of $bx^2$ is
nonnegative and expands as $\sum_\tau \tau(b)\tau(x)^2$ over real
embeddings. This form `realTraceQuadratic` is nonnegative everywhere by continuity.
Indeed `denseRange_evaluation` gives simultaneous approximation by taking
rational coordinates in the evaluated integral basis of `RealTensorSplitting`.
Testing on one coordinate at a time gives $\tau(b)\ge 0$. Since each
embedding is injective, $\tau(a)$ and $\tau(c)$ are nonzero and hence
$\tau(c)>0$.
