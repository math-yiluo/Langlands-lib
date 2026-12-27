# Alternating traces as test functions

The ordinary spectral measure in Arthur, *A stable trace formula I*,
§3, pp. 45–46, (3.11)–(3.12), integrates test traces. For the
distributional comparison in §10, pp. 144–146, Proposition 10.7,
one would like to multiply a detecting trace by functions distinguishing
the representations. This module supplies an algebraic method for
finite dimensional actions. The argument is internal to the comparison.

`MatrixTests` consists of linear maps $D_x:T\to M_{n(x)}(\mathbb C)$
on a common test space. Given two tests there must be a single test
realizing their product at every $x$. This condition works for a
nonunital test algebra. `tr` denotes the ordinary matrix trace of the
action.

For $N>0$ and three lists $l,f,r$ of $N^2$ tests, `alt` evaluates
the alternating trace of `MatrixInsertion` on their images. `realize`
uses closure under nonempty products and the signed sum over permutations
to exhibit one test with exactly this trace. `vanishes_at` gives zero at
smaller sizes. At a label of size $N$ where the action is surjective,
`detects_at` lifts the three lists of matrix units giving value one.
The lifts only have to attain those prescribed matrices at the chosen
label.

`factors N` is the complex submodule of functions $p$ such that every
product $p\,\mathrm{alt}(l,f,r)$ agrees with the trace of one test
simultaneously at all labels of size at most $N$. It contains the
constant one for $N>0$. In `mul_trace_mem`, replace the middle test in
each position in turn by a product with the new test on its left.
For each modified list use the defining property of $p$, sum the
resulting tests and divide by $N$. The trace insertion identity proves
that this realizes the product with the additional trace. Hence the
submodule is stable under multiplication by every test trace.

`zero_iff` reads an arbitrary matrix entry by tracing against a
matrix unit, assuming surjectivity. Consequently, labels with full
matrix images and equal trace functionals have the same action kernel
by `ker_eq`. If the trace functions are closed under complex
conjugation (`SelfAdjointTraces`), averaging a test and one realizing
its conjugate trace realizes the real part. Applying this also to
$i$ times the test proves `real_separates` for distinct kernels.
The closure and surjectivity conditions must be checked for any
specific family to which these results are applied.
