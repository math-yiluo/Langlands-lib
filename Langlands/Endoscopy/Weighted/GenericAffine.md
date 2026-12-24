# Generic affine data at a moving point

Let $\Omega/k$ be a field extension with a finite transcendence basis
$(Y_j)$. For a set $s\subseteq\Omega$, `GenericAffine k s Y y` means
that
$$
 y_i=b_i+\sum_j m_{ij}Y_j
$$
with linearly independent rows of $m$ over $\Omega$ and all coefficients,
including $b_i$, algebraic over $k[s]$. The coefficients may vary with
the parameters subject to this algebraicity condition.

* `GenericAffine.fixed` gives algebraic independence of $y$ over $k$ for
  $s=\varnothing$.
* `GenericAffine.moving` gives `IndependentComplement k y` for $s=\{t\}$,
  with no restriction on $t$. In particular the first-jet criterion
  `IndependentComplement.simple` applies when the rows describe velocities
  and values along a curve with coordinates algebraic over $k[t]$.

The proofs first take the subfield of elements in $\Omega$ algebraic over
$k[s]$. Restrict the independent rows to this field and extend them to
a basis of the space of row vectors. Extend the family $y$ to a family
$z$ indexed like $Y$ by evaluating the extra rows on $Y$ with zero
constant term. Every row of the basis evaluates to an element algebraic
over $k[s,z]$, since on the original rows we only need to subtract the
constant terms. Induction on the linear span gives the same for the
coordinate rows. Hence each $Y_j$ is algebraic over $k[s,z]$.

Whenever a family indexed like $Y$ makes all $Y_j$ algebraic over its
generated algebra, it makes $\Omega$ algebraic as well. Its cardinality
is the transcendence degree, so the finite spanning family is a
transcendence basis. This proves the fixed case by restriction to $y$.

In the moving case suppose $z$ is dependent. The criterion for extending
finite independent subfamilies yields an index $i$ such that $z_i$ is
algebraic over some other coordinates. Replace $z_i$ by $t$. The omitted
coordinate is still algebraic over the new coordinates, so every $Y_j$
is algebraic over the new family. This family is a transcendence basis
by the same cardinality argument. Deleting $i$ therefore leaves an
independent family in $z$. The conclusion passes to $y$.
