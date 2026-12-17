# A principal adic completion as a closed unit ball

Let $f:R\to K$ be a homomorphism from a commutative ring to a complete ultrametric normed field. Fix $\pi\in R$ and put $c=|f(\pi)|$, where $0<c<1$. Suppose that for all $n\geq 0$,
$$
  a\in(\pi)^n \quad\Longleftrightarrow\quad |f(a)|\leq c^n,
$$
and that $f(R)$ is dense in the closed unit ball. The case $n=0$ of the equivalence ensures that $f(R)$ lies in that ball.

`Langlands.AdicUnitBall.ComparisonStatement` asserts that $f$ extends to an injective ring homomorphism from the $(\pi)$-adic completion of $R$ to $K$ with image exactly the closed unit ball. Any other extension whose image lies in that ball equals this one.

This auxiliary completion criterion relates the integral scalars used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.1 and Proposition 8.2.5, printed pp. 143–144, to an adic model of the completed unramified integer ring. Its hypotheses express agreement between the ideal powers and the norm bounds used to take limits. No local compactness of the target field is required.
