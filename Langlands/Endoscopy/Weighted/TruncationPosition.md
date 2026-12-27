# General position above the relative truncation space

Let $E$ be a finite-dimensional real inner product space. Fix countably many
subspaces $W_i$ and countably many points $v_y$ of $E$. Write $p_i$ for
orthogonal projection to $W_i$. `Truncation.GeneralPosition` requires
$$
 p_i(\eta)\ne p_i(v_y)\qquad (W_i\ne 0,\ \text{all }y).
$$
This is a linear algebra formulation of the avoidance conditions occurring
when one truncates by projected lattice points.

The inverse image of $p_i(v_y)$ under $p_i$ is a proper affine subspace
when $W_i\ne 0$. More generally, for an affine map $s$ the corresponding
inverse image under $p_i\circ s$ is proper as soon as some point of the
image of $s$ avoids that particular equality. A proper affine subspace has
Haar measure zero. Taking a countable intersection of full measure sets
proves `ae_generalPosition_affine` and, by the identity map, `ae_generalPosition`.

Now let $A$ be any subspace with orthogonal projection $p$. Take one point
$z$ in general position and consider the section
$$
 s(\xi)=\xi+z-p(z),\qquad \xi\in A.
$$
Its image contains $z$ and hence satisfies the avoidance hypothesis for
every equality. Applying the affine result to this section gives
`ae_lift_generalPosition`. Almost every $\xi\in A$ has a lift in general
position. The argument includes $A=0$.

For a fixed Levi row with roots $R$, let $L$ be the flat at $N$ and $a$
the base flat. `InvariantCut.InGeneralPosition` uses the subspaces
$\operatorname{centralSpace}(U)\cap L^\perp$ for **all** $U\subseteq R$
and the projections of integral cocharacters to the fixed ambient space.
This finite family of subspaces and the countability of the finitely
generated cocharacter group give `ae_lift_inGeneralPosition` on
$a\cap L^\perp$, the space of the [face lattice](FaceLatticeSpectrum.md).
No characterization of which subfamilies arise from parabolics is needed.
