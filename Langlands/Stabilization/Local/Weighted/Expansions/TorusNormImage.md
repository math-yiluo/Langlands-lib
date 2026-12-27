# Rational images of products of norm equations

`TorusNormImageStatement` formalizes the rational image assertions of
Mœglin–Waldspurger, volume I, III.2.2 (2)–(3), pp. 323–324, for the
non-archimedean case. The p-adic field `F` in the statement plays the
role of the splitting field $E$ there.

Set $S=F^\times$. For a finite set $I$, let $V\subset S^I$ be a subgroup
containing all $N$-th powers, with $N>0$. The conclusion supplies a finite
index set $J$, elements $d_j\in V$, and for every $j$ and every exponent
row $m\in(\mathbb Z/N\mathbb Z)^I$ a finite abelian Galois extension
$E_{jm}/F$ inside the algebraic closure. Its field norm has image
$$
  S^N\langle\phi_m(d_j)\rangle,\qquad
  \phi_m(x)=\prod_{i\in I}x_i^{\operatorname{val}(m_i)},
$$
where `val` is the least nonnegative representative. This is the
rank-one use of local class field theory in III.2.2.

`normBlock` consists of tuples $(x,(u_m)_m)$ satisfying
$\phi_m(x)=N_{E_{jm}/F}(u_m)$ for all $m$. For fixed $j$ its projection
has image $(S^I)^N\langle d_j\rangle$. `normBlockProduct` takes one
such tuple for every $j$ and multiplies their projected coordinates.
Its image is exactly $V$.

These are statements about groups of rational points and actual
field norms. The algebraic realization of the pullbacks by tori
and the connectedness of the geometric kernels are outside the
statement.
