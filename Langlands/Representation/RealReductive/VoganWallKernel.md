# Nonzero degrees in the anti-fixed wall centralizer

The construction `planeLine f x r` is the complex span of $f(x)+rx$ when
$|r|=2$ and zero otherwise. Suppose $f^2(x)=4x$, $f(y)=ry$ with $r$ real
and nonzero, and $f(y)=ax+bf(x)$. Then `mem_planeLine` places $y$ in
this subspace. If $f(y)\ne0$, comparing $f^3(y)$ with $4f(y)$ gives
$r^2=4$. Applying $f+r$ to $f(y)$ now gives both $2r f(y)$ and
$(a+br)(f(x)+rx)$. No linear independence hypothesis is needed.

For a reduced restricted root with a compact fixed vector and a normalized
triple in a minimal pair, take $K=E-F$, $x=1\otimes(E+F)$ and
$f=\operatorname{ad}(i\otimes K)$. The bracket formulas of `VoganWallPlane`
give $f^2(x)=4x$. A generic split wall element commutes with $K$.
By `minusSpace_centralizer_parts`, the anti-fixed vectors centralizing this
element have real and imaginary parts in the self-adjoint real centralizer.
The real `bracket_wall` formula applied to both parts places $f(y)$ in
the plane above. Thus `smallKernel` establishes `HasSmallKernel` at degree
two, using `planeLine_finrank` in each nonzero degree.

Finally, `eigen_re_bound` applies `MeetsGradingBound.abs_eigen_re_le` to
this kernel estimate and `compactGenerator_mem_derived`. The real part of
an eigenvalue of the imaginary compact generator on a type satisfying the
grading bound at universes zero has absolute value at most one. These
calculations are internal consequences of the rank-one and grading lemmas.
