# Parameters on a smooth Henselian fibre

`Langlands.CommutativeAlgebra.HenselianParametersStatement` concerns a
smooth algebra $A$ over a commutative Henselian local ring $R$ with
maximal ideal $\mathfrak m$. Fix an $R$-algebra map $x:A\to R$ and a
subset $S\subseteq A$. An integral tangent at $x$ is an $R$-algebra
map $A\to R[\epsilon]/(\epsilon^2)$ whose constant term is $x$.
Assume that whenever its $\epsilon$-coefficient belongs to $\mathfrak m$
on every element of $S$, it belongs to $\mathfrak m$ on all of $A$.

The statement asserts the existence of a finite family $f_1,\ldots,f_n$
in $S$ with two simultaneous properties.

* Evaluation $y\mapsto (y(f_i))_i$ gives a bijection from the $R$-algebra
  maps congruent to $x$ modulo $\mathfrak m$ onto the tuples congruent
  to $(x(f_i))_i$ modulo $\mathfrak m$.
* For every $a\in A$ there are $\ell_i\in R$ such that
  \[
  a-x(a)-\sum_i\ell_i(f_i-x(f_i))\in(\ker x)^2.
  \]
  Scalars here act via the structure map to $A$.

This is an internal formulation of local coordinates for smooth
algebras. The first property describes a complete residue fibre.
The second gives a first-order expression at the chosen section for
each regular function, as needed for estimates on differences of two
sections of the fibre over a valuation ring. This module states the
result.
