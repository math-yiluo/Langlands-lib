# Total positivity for a real multiplication factor

Let $A$ be an abelian scheme of positive dimension over an algebraically
closed field, $\mu$ a rational polarization and $\rho$ an action of a
totally real number field $F$ by rational endomorphisms self-adjoint for
$\mu$. Suppose $\mu\circ\rho(c)$ is the pullback of a rational polarization
of $B$ by a rational map $f:A\to B$, for some nonzero $c\in F$.
`positive_of_polarization_factor` proves that every real embedding sends
$c$ to a positive number. The proof takes a prime invertible in the field.

`actionDegree` is the rational functional sending $x$ to the mixed degree
of $\mu\circ\rho(x)$ against a chosen line bundle. Use the ample diagonal
bundle for an integral polarization representing a positive multiple of
$\mu$. The geometric Tate rank at the chosen prime gives a nonzero Tate
space, so the rational endomorphism ring is nontrivial and the field action
is faithful. Thus for $x\ne0$ the value on $x^2$ is positive by
`mixedDegree_pullback_pos`, since self-adjointness identifies the relevant
map with the pullback by $\rho(x)$. The value on $cx^2$ is nonnegative by
the same argument applied to $f\circ\rho(x)$, treating the zero map separately.
The claim follows from `TotallyReal.positive_of_sq_test`.
