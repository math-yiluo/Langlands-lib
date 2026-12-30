# The polynomial of a logarithmic weight

`logarithmicWeight` proves `LogarithmicWeightStatement`. It computes the spectral value of a smooth family whose restriction to one regular line has exponential chamber terms. This is the algebraic reduction to products of logarithms used in the estimates for weighted orbital integrals.

Let $n$ be the dimension of the relative space. The basis of simple roots gives the same number $n$ of factors in each chamber denominator. On the line $t\Lambda$ the denominator therefore scales by $t^n$. By `smoothExtension` the chamber sum has a smooth extension, whose value at zero is `familyZeroValue` by density of regular points. Multiplying its restriction to the line by $t^n$ gives the sum of the exponentials with the denominators evaluated at $\Lambda$. This holds off zero by cancellation and at zero by continuity.

Take the $n$th real derivative at zero. The Leibniz formula for the scalar product leaves only the term $n!$ times the value at zero. Repeated differentiation of $\exp(z_P t)$ gives $z_P^n$ there. Dividing by $n!$ gives the first formula, including rank zero.

Finally expand each power of $\sum_i b_{P,i} u_i$ using `Finset.sum_pow'` and interchange the finite sums. The coefficient of an ordered tuple $j$ is the chamber sum of $\prod_k b_{P,j(k)}$ divided by the corresponding chamber denominators and by $n!$. This works with repeated indices and is independent of both $u$ and the family realizing these exponents.
