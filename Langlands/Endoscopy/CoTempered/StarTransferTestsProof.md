# Constructing the transfer map from finite interpolation and descent

`Langlands.Endoscopy.CoTempered.starTransferTests` proves
[`StarTransferTestsStatement`](StarTransferTests.md) at the universe levels
`u, v, w, b` of the statement. Write $e_j$ for `A.eval j` and $b_j$ for
`A.pair j`. The proof uses the three fields `separates`, `interpolate` and
`descent` of the given `StarTransferTests` structure, in two private lemmas
and the final construction.

## Equality from the tests

The private lemma `StarTransferTests.unique` states that two vectors $a,d$ of
$W$ with $e_j(a)=e_j(d)$ for every index $j$ are equal. Indeed $a-d$ has
every test equal to zero, so it vanishes by `separates`.

## One vector fitting every test

The private lemma `StarTransferTests.realizes` gives, for each $x,y$, a vector
$a\in W$ with $e_j(a)=b_j(x,y)$ for every index $j$, not only for the indices
of a finite set.

Let $V$ be the finite-dimensional subspace supplied by `interpolate` for
$x,y$. For a finite set $s$ of indices let $K(s)$ be the common kernel of
the tests $e_j$, $j\in s$, on $V$, a subspace of $V$. Since $V$ is finite
dimensional, the dimension of $K(s)$ is a natural number. By `Nat.find`
choose $s$ for which this dimension is minimal. Interpolation for $s$ gives
$a\in V$ fitting the tests in $s$.

Let $j$ be any index and $t=s\cup\{j\}$. Then $K(t)\le K(s)$, and minimality
gives $\dim K(s)\le\dim K(t)$, so $K(t)=K(s)$ by
`Submodule.eq_of_le_of_finrank_le`. Interpolation for $t$ gives $d\in V$
fitting the tests in $t$. The difference $a-d$ lies in $K(s)$, since $a$ and
$d$ agree on the tests of $s$, hence in $K(t)$. Thus
$e_j(a)=e_j(d)=b_j(x,y)$.

This argument needs that $V$ is chosen before the finite set of indices, as
the statement requires: the kernels $K(s)$ for the different sets $s$ all
lie in the same finite-dimensional space.

## The bilinear map and the Jacquet identity

Choose, by `choose`, for every $x,y$ a vector $f(x,y)$ as in
`StarTransferTests.realizes`. Thus $e_j(f(x,y))=b_j(x,y)$ for every $j$,
which is the second conclusion of the statement. The map $f$ is additive
and homogeneous in $y$ for fixed $x$, and in $x$: in each case both sides
have the same tests by linearity of $e_j$ and bilinearity of $b_j$, so they
are equal by `StarTransferTests.unique`. This defines
$T:X\to_{\mathbb C}Y\to_{\mathbb C}W$ with $T(x,y)=f(x,y)$.

For `DividedTransfer.Compatible F G J T` fix $x,y$ and an index $j$. Apply
`descent` to $j$, the singleton $\{f(x,y)\}$ in $W$ and the singleton
$\{(x,y)\}$ in $X\times Y$. It gives indices $q_1,\dots,q_n$ and complex
coefficients $c_1,\dots,c_n$ with
$$
e_j(Jf(x,y))=\sum_l c_l\,e_{q_l}(f(x,y)),\qquad
b_j(Fx,y)+b_j(x,Gy)=\sum_l c_l\,b_{q_l}(x,y).
$$
The right sides agree term by term by $e_{q_l}(f(x,y))=b_{q_l}(x,y)$. The
left side of the second identity is
$e_j(f(Fx,y)+f(x,Gy))$. Hence $J(T(x,y))$ and $T(Fx,y)+T(x,Gy)$ have the
same tests, and they are equal by `StarTransferTests.unique`. Only the
singleton case of `descent` enters.

## Source

The statement is the linear algebra used for the ordinary transfer diagram
preceding Proposition C.4.1 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
Appendix C, pp. 171–173; see [the statement page](StarTransferTests.md)
for its hypotheses. This page describes the Lean proof of the criterion.
