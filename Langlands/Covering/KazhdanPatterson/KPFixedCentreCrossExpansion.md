# One system of coefficients for all pairs of tests

This linear algebra argument extracts a consequence of the finite samples
in `HasKPCrossSpan`. Suppose the tests are $g\in G$ and $f\in F$. Write
$p(g),q(f)$ for the two targets and $x_{u(i)}(g),y_{v(i)}(f)$ for the two
values from an index $i\in Q$. The parameters $u(i),v(i)$ can be the full
isotypic characters even when only certain tests are allowed.

`HasKPCrossExpansion` asks for a subset $B\subseteq Q$ with distinct pairs
$(u(i),v(i))$ and coefficients $c_i$ such that for all $g,f$,

$$
p(g)q(f)=\sum_{i\in B}c_i x_{u(i)}(g)y_{v(i)}(f).
$$

For each pair of tests, all the products on the right vanish off a finite
set. The coefficients can be complex and the finite set may vary with
the tests.

`HasKPCrossExpansion.of_span` assumes that for each $f$ there are finitely
many $u(i)$ with $y_{v(i)}(f)\ne0$, and symmetrically for $g$. It also
assumes the span property on every finite sample of test pairs, including
samples with zero target values.

Choose one representative for each parameter pair occurring in $Q$.
This leaves the sample spans unchanged. A row $r(g,f)$ of products on the
representatives has finite support, since its contributing pairs belong to
the product of the two finite parameter sets for $f,g$.

To assign $r(g,f)\mapsto p(g)q(f)$ linearly, take any finite relation on
rows. Its coefficients define a functional on the space of samples indexed
by the support of the relation. This functional kills each column and hence
the target by the span hypothesis. Thus the kernel of the linear combination
map for the rows lies in the kernel of the corresponding target map.
`common_functional` descends the latter to the range of the former via the
quotient by its kernel and extends it to the entire function space. Its
values on the single-coordinate vectors give the common coefficients,
since each row is a finite sum of multiples of these vectors.
