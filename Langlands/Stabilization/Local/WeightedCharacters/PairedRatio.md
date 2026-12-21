# Opposite weights and regularity on the imaginary axis

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1178–1179, pair opposite weights in the maximal Levi case.
`PairedRatioStatement` formulates the derivative in equation (1) and its
holomorphic continuation in the scalar coordinate $z=d\alpha(\lambda)$.
The distinction between two variations matters for this equation.

## The two increments

Let $L,M$ be partial L-functions for $\alpha,-\alpha$, respectively, with
Euler denominator polynomials $p_i,q_i$ and residue cardinalities $N_i>1$,
as in `HasPartialL`. Put $f(z)=L(z)/L(z+1)$ and $g(z)=M(z)/M(z+1)$.
By the convention of `SpectralShift`, the two values at $\lambda$ are
$f(z)$ and $g(-z)$. The function `pairedVariation f g c z` is

$$
 V_c(s)=\frac{f(z+s)}{f(z+s/2)}\frac{g(-z+cs)}{g(-z+cs/2)}.
$$

At points where the two factors are differentiable and nonzero at their
respective base points, the statement gives

$$
 V_c'(0)=\tfrac12\left(\frac{f'(z)}{f(z)}+c\frac{g'(-z)}{g(-z)}\right).
$$

In equation (1) on p. 1178 both logarithmic derivatives are taken in their
own scalar arguments, with a plus sign. This is $c=1$ and gives
`pairedLogDeriv f g z`. In contrast, the display defining the variation
above the lemma uses $\lambda+\Lambda$ for both weights. Read literally,
with $s=d\alpha(\Lambda)$, this gives $c=-1$ since
$d(-\alpha)(\Lambda)=-s$. The two formulas do not in general agree.
The regularity assertion here concerns the symmetric expression (1),
which also enters the sum over weights on p. 1179.

## Duality and cancellation

The input from duality of the two weight spaces and unitarity is imposed
at the level of the Euler denominators, as $q_i=\overline{p_i}$
(coefficientwise). Deriving this relation for a given parameter is external
to this statement. With the convention $N_i^{-s}$ in both Euler products,
the reflection identity is $g(s)=\overline{f(\bar s)}$ on punctured germs.
This spells out the convention used here in place of the minus sign in
the argument of the contragredient formula on p. 1179. The evaluation at
$-z$ already accounts for the inverse weight.

For $\operatorname{Re}z=0$, the orders of $f$ at $z$ and $g$ at $-z$
are equal. There is an analytic function germ $H$ at $z$ agreeing with
`pairedLogDeriv f g` throughout a punctured neighborhood. At each $w$ in
a sufficiently small punctured neighborhood, $H(w)$ is also the derivative
at zero of the symmetric variation based at $w$. No value assigned by total
division at a zero or pole is asserted to be the regularized value.
