# Extension across a single wall

Smooth extensions from chambers are used in the proof of (3) in
Mœglin–Waldspurger, vol. 1, I.5.2, pp. 122–123. The construction here
is an auxiliary analytic result for deriving such extensions from
bounds on derivatives.

A `Slice` consists of an open convex set $U$, a real linear form $\ell$
and a vector $v$ with $\ell(v)=1$ such that $U+[0,\infty)v\subset U$.
Write $U^+$ and $U^-$ for the intersections with the strict positive and
negative half-spaces. `BoundedSmooth` on a set requires smoothness there
and, for each order including zero, a uniform bound on the ambient
Fréchet derivative of that order.

For finite-dimensional real normed domain and real Banach target,
`Slice.extend` with operator weights as in `ChamberReflection` takes a
`BoundedSmooth` function $f$ on $U^+$ to a `BoundedSmooth` function on
$U$ agreeing with $f$ on $U^+$ (`boundedSmooth`, `agrees`). In particular
one can take `Extrapolation.weights.operators` on the target.
The bounds on the extension may differ from the original bounds.

The first derivative bound on the convex positive side gives a Lipschitz
estimate. Completeness then gives a continuous extension $\bar f$ to
its closure, still bounded. For $x\in U$ the formula is

$$
g(x)=\sum_i A_i\bar f\bigl(x+b_i\max(0,-\ell(x))v\bigr).
$$

On the positive side the operator sum is the identity. On the wall the
argument lies in the closure by taking small positive steps along $v$.
On the negative side the argument belongs to $U^+$ by translation
stability and $b_i>1$. Uniform summability gives continuity and a bound
on $U$.

Apply the same construction to $Df$ with the derivative weights for
$P(x)=\ell(x)v$. This gives a continuous function $h$. On $U^-$,
`negative_derivative` differentiates the series term by term using the
summable bound from the derivative weights, giving $Dg=h$. On $U^+$
this follows by agreement. The generic segment extension theorem of
`Langlands.Analysis` now gives the derivative on the wall as well.
Its hypotheses hold with one hyperplane and no exceptional intersections,
since $g$ and $h$ already have continuous limits. Induction on the order
applies the same argument to the reflected extension for $Df$.
The norm of its order $n$ derivative gives the bound at order $n+1$
for $g$.
