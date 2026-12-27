# A reflection block in absolute torus coordinates

The comparison of normalizations in Mœglin–Waldspurger I.6.3 (13) motivates
the reflection argument developed here. This module obtains the torus block
for an orthogonal family of roots from explicit lattice data. The statement
works with a commutative group $K$ of parameters.

`AbsoluteTorus` evaluates the coroot lattice in degree zero, additively in
the lattice and multiplicatively in the parameter. In degree one it identifies
the torus with characters of the integral root lattice valued in $K$. It
requires the differential on individual coroots to evaluate at a root $j$
as the quotient of Cartan powers for $j$ and $\tau j$, where $\tau$ is the
twist on characters in the pullback direction. `Acts` specifies the action
of the element under consideration on those cocharacters and on the
adjoint coordinates by pullback, with no action on the scalar.

Take an orthogonal finite set $S$ preserved by $\tau$, with induced
permutation $\sigma$. Assume the cocharacter action negates each coroot
in $S$ and the character pullback sends $x$ to
$$x-\sum_{j\in S}\langle x,j^\vee\rangle j.$$
The latter correction evaluates to one on the common kernel of $S$,
so `fixed` proves the whole degree-one action fixes this kernel. The
coroot product is inverted by `inverted`. Evaluating its differential at
$j$ leaves only the two diagonal powers in the quotient. Hence
`differential` gives $(t_j/t_{\sigma j})^2$. `constant` identifies the
constant tuple with evaluation of the coroot sum.

`block` combines these identities with a supplied homomorphic section
of the evaluations at $S$ on the adjoint character lattice. The sections
and actions for a wall in the pinned diagram are separate inputs to
this general construction.
