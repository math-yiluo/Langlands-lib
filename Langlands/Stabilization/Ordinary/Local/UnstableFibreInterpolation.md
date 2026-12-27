# Interpolation by unstable tests

At the two auxiliary places in Arthur, *A stable trace formula III*,
§7, p. 109, the quasisplit case with nontrivial character calls for
tests with zero stable orbital integrals. `UnstableFibreInterpolationStatement`
gives a sufficient local criterion for this choice.

Use a finite place of a number field and `LocalTestData` with trivial
central subgroup. Assume the selected component $i$ is locally compact,
Hausdorff and totally disconnected and the orbital measures give
convergent integrals. For every strongly regular $s$ in every component,
choose representatives $R(s)$ of the rational conjugacy classes in its
geometric conjugacy class. Use `Measures.stable` with these representatives,
so the stable integral is the discriminant weight at $s$ times the sum
of the classical orbital integrals.

Fix a strongly regular $t$ in component $i$. Index $R(t)$ bijectively
by a finite abelian group $D$, with representatives $x_d$ having the
same discriminant weight as $t$. Assume a continuous parameter $P$ on
the component with values in a zero-dimensional space. It is constant
under rational conjugation and takes the same value at $s$ and at each
member of $R(s)$. For each test, assume the stable integral at $s$ is
equal to the one at $t$ whenever $P(s)$ lies in some open neighborhood
of $P(t)$ depending on the test.

Let $\Delta(k,d)=\chi_k(d)\Delta(k,1)$ for distinct characters of $D$
and nonzero base values, with $\chi_{k_0}$ trivial. Given complex values
$b_k$ with $b_{k_0}=0$ and an open neighborhood $U$ of the $x_d$, there
is a test supported on component $i$ in $U$ with
$$
\sum_d \Delta(k,d)I(x_d,f)=b_k
$$
for all $k$, where $I$ is the normalized ordinary orbital integral.
All stable orbital integrals of this test vanish, on every component.
The assertion leaves the existence of the parameter, its local
constancy property for the stable integrals, and the relative formula
for the actual factors as explicit hypotheses.
