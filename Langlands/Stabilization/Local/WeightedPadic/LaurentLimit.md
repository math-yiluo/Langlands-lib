# Taking limits of separated fractions

This is a linear algebra argument for the chamber limit. A separated function
is a finite sum of products $\chi_x(s)g(y)$ of a phase and an arbitrary
function of displacement. The exponential addition law proves closure under
multiplication. Any linear functional in $y$ sends such sums to Laurent
polynomials in $s$, represented by finitely supported coefficients.

`Fraction S f` uses a single pair of separated functions $n,d$ such that,
for each $s\in S$, $d(s,-)$ is continuous and nonzero at zero and
$f(s,y)d(s,y)=n(s,y)$ near zero. Multiplication and addition use the product
of the denominators. For inversion, continuity and nonvanishing of the
original function at zero allow one to switch numerator and denominator.

Suppose $f(s,-)$ tends to $w(s)$ along a nontrivial filter approaching zero.
The limit on the subspace of convergent functions is linear by uniqueness,
so `LinearMap.exists_extend` gives an algebraic extension $L$ to all
functions. Apply $L$ to the numerator and evaluation at zero to the
denominator. On $S$ their values are $w(s)d(s,0)$ and $d(s,0)$, giving a
single Laurent quotient for the limit. Continuity there follows by continuity
of the phases. This argument permits poles in individual summands of the
numerator, as arise from the chamber theta factors.
