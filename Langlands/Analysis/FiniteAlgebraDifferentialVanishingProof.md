# Vanishing by a differentiation eigenvector

`Langlands.Analysis.finiteAlgebraDifferentialVanishing` proves
`FiniteAlgebraDifferentialVanishingStatement`. The model is the finite-codimension
argument in Harish-Chandra, *Discrete series for semisimple Lie groups II*,
Acta Math. 116 (1966), Lemma 64, printed p. 76.

Choose finitely many $A$-module generators $b_i$ of $B$. Each map
$a\mapsto T(p(a)b_i)$ factors through $A/I$, hence has finite-dimensional image.
By induction on the $A$-span of the generators, the sum of those images contains
$T(p(a)x)$ for every $a\in A$ and $x\in B$. Setting $a=1$ proves that $T$ has
finite-dimensional image.

Choose a complex-linear section $s$ of $T$ onto its image. The endomorphism
$f\mapsto T(zs(f))$ differentiates $f$ by hypothesis. If the image is nonzero,
this endomorphism has an eigenvector $f\ne 0$ of eigenvalue $c\in\mathbb C$.
Differentiating its squared norm gives

$$
(\|f(t)\|^2)'=2\operatorname{Re}(c)\|f(t)\|^2.
$$

For nonnegative real part, the squared norm is nondecreasing and bounded above
by its limit zero at $+\infty$. For nonpositive real part, it is nonincreasing
and bounded above by its limit zero at $-\infty$. Both cases contradict $f\ne0$.
