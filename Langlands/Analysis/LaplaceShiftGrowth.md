# A Laplace eigenvalue bound from integral steps

Let $W$ be a finite-dimensional translation invariant space of complex functions
on a real vector space, and let $v_j$ be finitely many directions. Suppose
every $g\in W$ has `HasStepGrowth` with rate $d_j$ along both $v_j$ and $-v_j$.
This means that $|g(\pm n v_j)|$ is bounded by a constant times $\exp(d_j n)$
for natural numbers $n$. Constants may depend on the function, direction and
sign. If a nonzero $f\in W$ is twice continuously differentiable on the
specified lines and satisfies

$$
\sum_j \frac{d^2}{dt^2} f(x+t v_j)\bigg|_{t=0} = q f(x),
$$

then `laplaceProfiles.re_le` gives $\operatorname{Re}q\leq\sum_j d_j^2$.
The directions may be dependent and need not span.

This internal estimate is useful for scalar pairings of vector-valued radial
equations. Its proof uses only the finite-dimensional translation action and the
one-parameter character theorem `ContinuousCharacterReal.exists_eq_exp`.

First `exists_character_of_shift_invariant` chooses a nonzero invariant subspace
of minimal dimension. Each translation has a nonzero eigenspace in it over
$\mathbb C$. Commuting translations preserve that eigenspace, so it is the
whole minimal space. Any nonzero function there has nonzero value at zero.
Normalizing gives a character.

Apply this construction to the intersection of $W$ with the solution submodule
`laplaceProfiles`. On the line in direction $v_j$ the resulting character is
$\exp(a_j t)$. Growth at positive and negative integral multiples gives
$|\operatorname{Re} a_j|\leq d_j$ by the lower bound $e^x\geq x+1$. Evaluating
the equation at the origin gives $q=\sum_j a_j^2$, yielding the claimed bound.
