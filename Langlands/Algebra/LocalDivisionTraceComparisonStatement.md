# Trace comparison for a local central division algebra

`Langlands.CentralDivision.LocalDivisionTraceComparisonStatement` is an
internal statement about a finite-dimensional central division algebra $D$
of reduced degree $d$ over a characteristic-zero nonarchimedean local field $K$.
It compares $Q_D(x)=\operatorname{Trd}(x^2)$ with the ordinary trace of the
square on $\operatorname{End}_K(L)$ for some Galois extension $L/K$ of degree
$d$. In both cases below the $K$-linear isometry also identifies the linear
traces on the algebra coordinates, so it restricts to their trace-zero parts.

* For odd $d$ there is an isometry between the two forms.
* For even $d$ there are an involution $\tau\ne 1$ of $L$ over $K$ and a
  scalar $c\in K^\times$ outside the image of $y\mapsto y\tau(y)$.
  Adjoin $y\mapsto\operatorname{Tr}_{L/K}(y\tau(y))$ on the division side
  and $c$ times this form on the split side. The resulting forms are isometric.
  The product $y\tau(y)$ is a norm to the fixed field and the trace in the
  statement is taken all the way from $L$.

The formulation comes from comparing the powers in a cyclic presentation
as in `Langlands.Algebra.LocalDivisionCyclicBasis` with powers of the
corresponding field automorphism in the split algebra. Complementary powers
pair with one another. A nonzero power that is its own complement occurs
exactly in even degree and accounts for the two extra forms. This isolates
the arithmetic calculation relevant to comparing Killing forms for inner
forms of type A.
