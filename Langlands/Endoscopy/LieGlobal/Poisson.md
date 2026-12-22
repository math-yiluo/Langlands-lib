# Adelic Lie algebra Poisson summation under conjugation

`Langlands.Endoscopy.LieGlobal.AdjointPoissonStatement` isolates the pointwise identity in J.-L. Waldspurger, *Le lemme fondamental implique le transfert*, §10.11, p. 230, in the display following (3). The convention for the Fourier transform is in §1.1, p. 154, the global choices in §10.5, p. 216, and the integral to which the identity is applied in §10.9, p. 223. The source is `waldspurger-1997-le-lemme-fondamental-implique-le-transfert`, SHA-256 `a3f4cec3908ab9bb74c8f9c4988091700951568daf279c9f1549222406dbba21`.

Let $k$ be a number field and $G$ an affine group scheme over $k$ with natural finite Lie coordinates `c`. For any $k$-algebra $A$, `lieRow c A` reads the coordinates of an element of the actual Lie kernel $\mathfrak g(A)$ as a row of length $n$. These coordinates commute with change of coefficients, so the map $X\mapsto X_{\mathbb A}$ induced by $k\to\mathbb A_k$ is the ordinary diagonal embedding in coordinates. For $g\in G(\mathbb A_k)$ let $M$ be `adjointRowMatrix c g`, the transpose of the matrix of $\operatorname{Ad}(g)$ on columns. Thus $\operatorname{Ad}(g)$ acts on rows by right multiplication by $M$.

`IsInvariantGram c B` requires a symmetric matrix $B\in\mathrm{GL}_n(k)$ satisfying $M B M^t=B$ for all $g$, with the entries of $B$ mapped diagonally to the adeles. Let $\psi$ be a continuous nontrivial unitary additive character of the adeles trivial on $k$. The function $f$ belongs in these coordinates to [the adelic Schwartz–Bruhat space](../../Global/RankinSelberg/SchwartzBruhat.md). With $x,y$ denoting the corresponding rows, `lieFourier c B ψ f` uses the transform
\[
  \widehat f(x)=\int_{\mathfrak g(\mathbb A_k)} f(y)\,\psi\big(y(x B)^t\big)\,dy
\]
with additive Haar measure of rational covolume one. Symmetry identifies the argument of $\psi$ with $y B x^t$.

For every $g\in G(\mathbb A_k)$ the assertion is absolute convergence and equality
\[
 \sum_{X\in\mathfrak g(k)} \widehat f(\operatorname{Ad}(g)X_{\mathbb A})
 =\sum_{X\in\mathfrak g(k)} f(\operatorname{Ad}(g)X_{\mathbb A}).
\]
`Summable` applies to the series on the right. `HasSum` gives convergence of the series on the left to its value. Both are unordered complex sums. Taking $g$ inverse gives the integrand convention of §10.9.

The statement generalizes the pointwise step beyond the totally imaginary fields and reductive groups of §10. The reason is that [adelic row Poisson summation](../../Global/RankinSelberg/EqualAnalyticPoissonGL.md) only needs the invertible action, the rational duality and the Schwartz–Bruhat condition. Invariance gives $|\det M|_{\mathbb A}=1$ and $B M^{-t}=M B$. These are precisely the changes of modulus and frequency required for this application. The statement does not assert existence of the invariant form, a local factorization of the measure, or absolute convergence of the integral over the group quotient.
