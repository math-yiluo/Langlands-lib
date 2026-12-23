# Equivariant interpolation of twisted invariant coordinates

Let $R,S$ be $k$-vector spaces with actions $r,s$ of a finite group $\Gamma$
of invertible order. Let $T$ be homogeneous toral generators on which the
root datum action is linear. For each degree $d$ choose a subspace
$E_d\subset R\times S$ stable under the simultaneous action. One example
is the graph of restriction from a stable space of sections of a given
degree to a space of jets.

Suppose a tuple $y$ in $S$ satisfies `Compatible` for the matrices $M_g$
of the generator action. Write $d_i$ for the degree of generator $i$.
If each $y_i$ has some lift $z_i$ with $(z_i,y_i)\in E_{d_i}$, the theorem
`Compatible.interpolate` produces a compatible tuple $x$ in $R$ with
$(x_i,y_i)\in E_{d_i}$ for every $i$. Existence of the separate lifts is
an input to this linear argument.

The construction in `average` is
$$
 x_i=|\Gamma|^{-1}\sum_{a\in\Gamma}r_{a^{-1}}
          \left(\sum_j M_a(i,j)z_j\right).
$$
To check compatibility, expand $\sum_j M_g(i,j)x_j$. The product of the
matrices is $M_gM_a=M_{ag}$. Reindexing by $a\mapsto ag$ gives $r_g(x_i)$.
For an already compatible tuple every summand before division is the
original entry. In particular the analogous average in $S$ fixes $y$.
Since $M_a(i,j)$ vanishes for unequal degrees, each row combines pairs
in the same subspace $E_{d_i}$. Stability and linearity preserve membership
throughout the averaging, giving the required constraints.
