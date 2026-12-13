# Additive integration over inverse square classes

`Quadratic.square_integral` gives a change of variables for a characteristic-zero nonarchimedean local field $F$. It comes from the uniqueness of multiplicative Haar measure, applied after decomposing the simple intertwining integral by square classes.

Let $a_q$ represent $q\in F^\times/F^{\times 2}$ and put $p_q(y)=(a_qy^2)^{-1}$. Fix an additive Haar measure $dx$ giving zero mass to zero. There is a common scalar $c$ such that
\[
\int_F f(x)\,dx=c\sum_q\int_F g_q(y)\,dy
\]
whenever $g_q$ is integrable, $y\mapsto |y|g_q(y)$ is continuous on $F^\times$, and
\[
 |p_q(y)|f(p_q(y))=|y|g_q(y) \qquad (y\ne 0).
\]
Here $|\cdot|$ is the residue-normalized absolute value. No numerical value of $c$ is needed for a rank estimate.

`unit_integral` uses `UnitConjugation.unitHaarDensity` to convert $dx$ to $|x|\,d^\times x$ on the units. The modulus of multiplication is $|x|$ by `distribHaarChar_eq_residueNormalizedAbsoluteValue`. The assumption on zero lets this conversion account for the full additive integral.

For multiplicative Haar measure $\nu$, `haar_sum` proves that $\sum_q(p_q)_*\nu$ is Haar. Left translation permutes the classes, and a change of representative amounts to translation of $y$. The sum is finite by finiteness of the quotient by powers. Squaring on $F^\times$ is open with closed image. The image of a closed set $C$ is closed because its complement within the squares is the image of the complement of $C\cup(-C)$. The fibers have at most two points, so squaring is proper. This gives finiteness on compact sets for the pushforwards. The open maps $p_q$ cover the units and allow continuity of $x\mapsto |x|f(x)$ to be checked after composition. Integrability against the sum follows from the hypotheses on $g_q$. Uniqueness up to scale now proves the formula.
