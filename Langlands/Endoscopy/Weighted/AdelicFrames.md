# Transitions of framed torsors

`FrameDiagram` records a test $\eta$ over a scheme $Y$, tests $D_i$ and
maps from $V_i$ to both $D_i$ and $\eta$. The intended tests are the
generic point, discs, and their punctures. No covering hypothesis is
needed for these calculations. For a group scheme $H/Y$, the loop group
here is the full product $\prod_i H(V_i)$. The diagonal map restricts
$H(\eta)$ and the integral map restricts $\prod_i H(D_i)$.

A tuple $a$ realizes a torsor $F$ when sections $p$ over $\eta$ and $q_i$
over $D_i$ satisfy $a_i q_i=p$ on $V_i$. Simple transitivity constructs
this tuple from sections. Equivariance transports the equation across a
torsor morphism. The two scalar identities for a contracted product show
that the paired sections have transition the product of the two tuples.
For commutative $H$, the same sections in the inverse torsor have the
inverse transition.

Suppose $H$ is commutative, flat and locally of finite presentation.
For the trivial torsor the equation reads $a_i=pq_i^{-1}$ on each
puncture. Thus its tuples form exactly the product of the diagonal and
integral images, by `realizes_trivial`.

Fix a realization of $F$ by $a$. Given another realization by $b$, take
the differences of the two generic sections and of each pair of disc
sections. On the punctures the difference of the generic sections is
$b_i/a_i$ times the disc difference. Conversely, sections exhibiting
$b/a$ for the trivial torsor act on the original sections to realize $b$.
This proves `Realizes.iff_div`. It describes the ambiguity on one torsor.
Identifying torsors from transitions additionally needs a gluing argument.
