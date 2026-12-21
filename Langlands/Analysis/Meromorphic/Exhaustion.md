# Meromorphic continuation from regularized formulas on increasing open sets

`MeromorphicExhaustion` packages the data for extending a family by a countable sequence of regularized formulas. Its motivating example is the increasing sequence of open sets obtained by shifting a convergence domain into a positive chamber. This is a general gluing argument derived from the scalar identity theorem and the definition `IsMeromorphicOn` in `AnalyticSystems`.

Let $D_n$ be increasing connected open sets covering a complex normed space $E$. The fiber $V_s$ over $s\in E$ is a complex module, with no topology required. Suppose given entire scalar functions $d_n$ that are not identically zero, with $d_0=1$, and sections $B_n(s)\in V_s$. The required identities are

$$
B_n(s)=d_n(s)B_0(s)\quad(s\in D_0).
$$

A test $T_s\colon V_s\to\mathbb C$ is a family of complex linear maps. `Regular` requires $s\mapsto T_s B_n(s)$ to be complex differentiable on $D_n$ for each $n$. This condition specifies the parameter dependence needed of the test.

## One family for all tests

`domain` is $U=\bigcup_n(D_n\cap\{d_n\ne 0\})$. It is open, dense and contains $D_0$. At each point in $U$, `value` chooses one applicable index and divides $B_n$ by $d_n$. It equals $B_0$ on $D_0$ and is set to zero outside $U$.

For a regular test, `Regular.cross` proves that $d_i T B_j=d_j T B_i$ on $D_{\min(i,j)}$. The difference vanishes on the nonempty open set $D_0$ by the initial identities. It therefore vanishes on that entire connected set by `differentiableOn_eqOn_zero_of_isPreconnected`. Dividing by the chosen nonzero denominator gives

$$
d_i(s)T_s(\mathrm{value}(s))=T_s B_i(s)\quad(s\in U\cap D_i).
$$

Thus every $d_i$ clears all regular observations on this overlap, including at its zeros. If the observations separate the fiber there, `clear_of_separating` gives the corresponding vector identity. Local division proves holomorphy of the observations on $U$.

## Changes of parameter

`AdmissibleMap` requires a holomorphic map $p\colon X\to E$ of complex normed spaces such that no $d_n\circ p$ vanishes identically. Each nonvanishing locus is dense by `SeveralComplex.dense_ne_zero`. Intersecting an arbitrary nonempty open set with one $p^{-1}D_n$ that it meets proves density of $p^{-1}U$. On small balls inside $p^{-1}D_n$, the common denominator $d_n\circ p$ and the tested numerator give the local presentation in `IsMeromorphicOn`. This proves `Regular.meromorphic_comp` and, by taking the identity map, `Regular.meromorphic`.

For $X=\mathbb C$, zeros of a denominator are isolated. Near any point, on a sufficiently small punctured neighborhood, one therefore has the quotient of two analytic functions. `Regular.meromorphicOn_curve` gives `MeromorphicOn` on the entire complex plane in the one-variable sense. When $E$ is complete the Baire theorem gives a dense set of points at which all denominators are nonzero. For each fixed base point $s$, the maps $z\mapsto s+z(t-s)$ with $t$ in this set are admissible.
