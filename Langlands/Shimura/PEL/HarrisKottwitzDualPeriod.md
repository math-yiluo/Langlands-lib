# Descent on the dual of an isocrystal

Let $S$ be a vector space over $L$, and let $F$ be an invertible
$\sigma$-semilinear map. The dual map $F^*$ used here is defined by
$F^*(f)(Fz)=\sigma(f(z))$. The evaluation identity iterates to every
power. For a linear map $\pi$ and a field $J$ inside $L$ fixed by
$\sigma^r$, `fixedDual` is the $J$-space of functionals satisfying
$(F^*)^r(f)\circ\pi=f$. This is the period equation for the dual in a
virtual frame. `dualF_mem` gives stability under $F^*$ if $F$ commutes
with $\pi$. `comp_mem` gives stability under precomposition by every
linear map commuting with both operators.

Suppose $F^r b_i=\pi b_i$ on a basis $b$. Testing the period equation on
these vectors shows that its only conditions are $\sigma^r f(b_i)=f(b_i)$.
In particular the dual basis belongs to the descended space and spans the
full dual over $L$. When $J$ is the whole fixed field, `fixedBasis`
constructs a $J$-basis from this family. Independence follows by scalar
restriction. For spanning, lift each coefficient from the fixed field and
use the dual basis expansion. `fixedBasis_repr` recovers the coefficients
by evaluation on the original period basis.
