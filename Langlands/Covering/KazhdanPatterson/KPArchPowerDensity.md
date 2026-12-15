# Radial density for complex power transfer

Set $D(t)=2\cosh t-2$ (`gap`) with inverse $r\mapsto\operatorname{arcosh}(1+r/2)$ on the nonnegative half-line. The expression for $D$ comes from the squared lengths of the diagonal entries of norms $e^{t/2},e^{-t/2}$, subtracting two as in `excess`.

For a positive integer $n$, `powerJac` is the positive continuous function
$$J_n(t)=n\sum_{i=0}^{n-1}(e^t)^i(e^{-t})^{n-1-i}.$$
The finite geometric sum gives $J_n(t)D'(t)=nD'(nt)$, including $J_n(0)=n^2$ at the origin. `powerDensity` sends a complex-valued function $f$ to the function $g$ given on the nonnegative ray by $g(D(nt))=f(D(t))/J_n(t)$ for $t\ge0$. Continuity on that ray is preserved.

The monotone change of variables theorem applied separately to $D(nt)$ and $D(t)$ gives equality of integrals of $g$ above $D(na)$ and of $f$ above $D(a)$ for any real $a$. Evenness handles negative $a$. In real dimension two, radial Haar integration and the substitution $r=b+x^2$ express the integral of $f(b+\|z\|^2)$ as the measure of the unit ball times the tail above $b$. Consequently `integral_powerDensity` proves
$$\int g(D(na)+\|z\|^2)\,d\nu(z)=\int f(D(a)+\|z\|^2)\,d\nu(z).$$
The identities use Mathlib's total Bochner integral and do not assert convergence for arbitrary functions.
