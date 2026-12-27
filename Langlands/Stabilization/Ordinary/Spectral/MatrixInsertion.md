# Trace multiplication by insertion in an alternating word

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
and §10, pp. 144–146, Proposition 10.7, motivate recovering
coefficients by testing trace integrals. In a family of finite
dimensional test actions, a product of traces need not be the
trace of the product. The following elementary construction realizes
a trace multiplier on a particular family of alternating expressions.
It is an internal algebraic lemma for separation.

Fix $n\le N$. Write $I=\{0,\ldots,N^2-1\}$. For any alternating
multilinear form $a$ on $I$ copies of $M_n(\mathbb C)$, `trace_mul`
proves
\[
 \sum_{i\in I} a(x_0,\ldots,Bx_i,\ldots,x_{N^2-1})
   = N\,\operatorname{tr}(B)\,a(x).
\]
The trace is the ordinary sum of diagonal entries.

`insert` constructs the form on the left for any linear endomorphism
in place of left multiplication. If two arguments coincide, all
terms except the two insertions in those positions vanish. The
remaining terms cancel by transposition. This proves alternation.
It now suffices to compare the forms on tuples of distinct matrix
units. For $n<N$ such tuples do not exist, which also proves
`vanishes`. For $n=N$ each unit occurs once. In the expansion
$BE_{ij}=\sum_k B_{ki}E_{kj}$ only the term with $k=i$ survives,
as all other terms give repeated arguments. The $N$ choices of
column for each row yield the stated factor.

`word` takes the trace of the ordered product of $l_i x_i r_i$,
and `alternating` sums over permutations of the middle arguments
with their signs, without dividing by a factorial. `detects` proves
that for $n=N>0$ this expression can have value one. Index the
slots by pairs $(i,j)$ and fix a row $b$. Use
$l_{ij}=E_{bi}$, $x_{ij}=E_{ij}$ and $r_{ij}=E_{jb}$.
Every nonidentity permutation makes a factor zero. For the identity
each factor equals $E_{bb}$, an idempotent of trace one.

The uniform bound is on the sizes of the matrices. Applying the
construction to a particular representation family requires a
realization of the products and the chosen matrix units by tests.
