# Scheme points over a fixed subring

`FixedCoefficientDescentStatement` gives a criterion for descending points and
for testing whether they extend. Its motivation is the integral orbit condition
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2, p. 145. There
one changes both the field and its valuation ring and uses Frobenius on the
larger coefficients. The criterion here is a general observation about schemes
over a ring $R$.

Let $f:S\to T$ be an injective map of commutative $R$-algebras with $T$ local.
Suppose that $f(S)$ consists exactly of the elements fixed by every endomorphism
in a family $\sigma_i$ of $R$-algebra endomorphisms of $T$. For any $R$-scheme
$X$, a point of $X(T)$ comes from $X(S)$ exactly when changing coefficients
by each $\sigma_i$ fixes it. This describes the image even when $X$ is not
affine or separated.

Now suppose that $X$ is separated over $R$, that $T,F$ are reduced, and that
we have a commutative square of $R$-algebras

$$
\begin{matrix}
S &\xrightarrow{f}& T\\
\downarrow a && \downarrow b\\
F &\xrightarrow{j}& E
\end{matrix}
$$

with $b,j$ injective. Suppose the $\sigma_i$ extend along $b$ to endomorphisms
$\tau_i$ of $E$ fixing the image of $j$ pointwise. For $p\in X(F)$, the
condition $p\in\operatorname{im}(X(S)\to X(F))$ is equivalent to the image of
$p$ in $X(E)$ lying in the image of $X(T)$. No fixed-ring description of $F$
inside $E$ is needed for this second assertion.
