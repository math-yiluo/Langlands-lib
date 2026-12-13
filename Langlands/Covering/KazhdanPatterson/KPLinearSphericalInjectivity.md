# Injectivity of spherical eigenvalues in the linear model

This module derives the separation of ordinary spherical Hecke functions used
in the comparison of Kazhdan–Patterson, *Towards a generalized Shimura
correspondence* (1986), §3. It works in rank $m+1$ over a nonarchimedean local
field with a uniformizer $\pi$ of order one and an unramified scalar character
$\chi$. The injectivity and commutativity lemmas take compactness of the
integral subgroup as a hypothesis.

`linearSphericalTransform` evaluates a function on all spherical parameters
$\omega$ with $\omega(\mathbf 1)=\chi(\pi)$. In the ordinary model the vector
at $g$ is $\omega$ evaluated at the Iwasawa exponent of $g$. This follows by
applying the vector formula to an Iwasawa decomposition.

For $g=k\pi^d$ with $d$ decreasing, write $b$ for its Iwasawa exponent.
`IwasawaCartanComparison` gives equal totals and shows that each tail sum of
$b$ dominates the corresponding tail sum of $d$. Consequently the degree
$\sum_{i<j}(b_i-b_j)$ is at most that of $d$. If the reverse inequality holds,
the sums of all tail sums must agree. Each individual tail sum then agrees,
and subtracting consecutive tails gives $b=d$. Degree is unchanged by
subtracting the last entry from every coordinate.

Suppose a nonzero Hecke function has zero transform. Its support on the
quotient by the integral subgroup and scalars is finite and nonempty. For
each quotient element in this support choose a representative $k\pi^d$ with
last entry of $d$ zero. The summand is $\varphi(\pi^d)\omega(b)$ independently
of the representative. Choose a tuple $t$ of maximal degree among these $d$.
As $\varphi(\pi^t)\ne 0$, the coset of $\pi^t$ occurs in the support. Use
$\pi^t$ itself as its representative.

`SphericalLattice.sum_fiber_eq_zero` isolates the terms with normalized
Iwasawa exponent $t$. This set contains the chosen coset. For every other term
in the set, the degree argument gives $b=d=t$. Thus each term contributes the
same nonzero coefficient $\varphi(\pi^t)$, an impossibility over $\mathbf C$.
This proves triviality of the kernel. Applying it to a difference gives
`linearSphericalTransform_injOn`. Convolution closure and multiplicativity of
the eigenvalues now give `linearSphericalConvolution_comm`.
