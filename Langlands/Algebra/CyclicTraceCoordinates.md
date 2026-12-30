# Trace in cyclic coordinates

This is the common calculation behind the split and division cases of
`LocalDivisionTraceComparisonStatement`. It is derived from the multiplication
rule of a cyclic presentation as in `Langlands.Algebra.LocalDivisionCyclicBasis`.

A `CyclicTrace.Model` has an embedding $\iota:L\to B$, a generator $j$
with $j\iota(x)=\iota(\sigma x)j$ and $j^d=c\in K^\times$, and a $K$-linear
functional $T$ with $T(ab)=T(ba)$ and $T(1)=d$. Here $[L:K]=d$,
$\dim_K B=d^2$, and $\sigma$ has order $d$. For the trace formulas assume
$L/K$ is finite Galois in characteristic zero.

`trace_aut` compares $T(\iota(x)j^d)$ and $T(\iota(\sigma x)j^d)$ by
moving one $j$ cyclically and cancelling $c$. Since $\sigma$ generates,
summing over all automorphisms and cancelling $d$ gives
$T(\iota(x))=\operatorname{Tr}_{L/K}(x)$. When $\sigma^n$ moves $y$, write
$x=z(\sigma^n y-y)$. Then $\iota(x)j^n$ is a commutator and has trace zero.

`assemble` sends $X$ to $\sum_i\iota(X_i)j^i$ for $0\le i<d$. If $X_i\ne0$,
multiply this sum on the left by $\iota(X_i^{-1})$ and on the right by
$j^{d-i}$. Only the term of exponent $d$ survives under $T$, giving
$cd\ne0$. Thus the map is injective and equal dimensions give `equiv`.
The linear trace sees just the constant coefficient. Expanding the square,
`trace_square` sums `term` over ordered pairs of exponents. A sum of exponents
zero gives the field trace of $X_0^2$, a sum $d$ gives
$c\operatorname{Tr}_{L/K}(X_i\sigma^i X_k)$, and all other terms vanish.
