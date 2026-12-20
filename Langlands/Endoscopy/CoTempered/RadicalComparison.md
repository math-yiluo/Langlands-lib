# Radical quotients for a maximal reflection

`MainDiagram.RadicalComparisonStatement` isolates the homeomorphism used
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Theorem 6.5.1, Step 3 (pp. 115–116). It uses the left
quotient convention of §1.7, encoded by `GenericIntertwining.WeylQuotient`.

Let $P=MN$ be the outer parabolic and $P_0=M_0N_0$ a refinement as in
`GenericIntertwining.Refinement`. In particular $N_0=L N$ for the inner
radical $L=M\cap N_0$, and the projection $P\to M$ is continuous. The
same group element $w$ normalizes both Levi subgroups. `Reflection` requires
$L\subseteq w N_0 w^{-1}$ and $N\cap w N_0 w^{-1}=1$. These are the
root conditions that keep the inner radical positive and move the maximal
radical to the opposite side.

The statement asks for a homeomorphism

$$
 (N\cap w N w^{-1})\backslash N \longrightarrow
 (N_0\cap w N_0 w^{-1})\backslash N_0
$$

sending $[n]$ to $[n_0]$ whenever $n_0 n^{-1}\in L$. In particular it
uses the inclusion of $N$ in $N_0$. The decomposition of an element of
$N_0$ as $l n$ explains the inverse coordinate $n$.

Suppose a measure on a common parameter space $X$ pushes forward to the
two quotient measures via representatives $u:X\to N$ and $u_0:X\to N_0$
with $u_0(x)u(x)^{-1}\in L$. The same homeomorphism must preserve these
measures. This allows the same self-dual measures on moving root spaces in
both integrals. The statement takes the two parametrizations and pushforward
formulas as hypotheses and leaves the verification for any particular choice
of root coordinates to the application.
