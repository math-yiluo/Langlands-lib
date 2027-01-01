# Full-dimensional intersections are leading

The strict inequality in `smaller_of_nonleading` uses the dimension hypothesis
on the two original Levis. If the common Levi has dimension at least that of
the target Levi, both of its inclusions are isomorphisms. Indeed, each is a
closed immersion of smooth affine groups with connected target, and a proper
one would strictly lower Lie dimension. Compose the inverse target inclusion,
the isomorphism of the two intersection groups, and the source inclusion.
The square in the intersection datum identifies its point map with conjugation
by the representative $z$. The isomorphism and its inverse act continuously on
rational points.

## From ordinary conjugation to the twisted coset

For a chart parabolic, suppose a closed subgroup $J$ contains the Levi and its
conjugate by $p^{-1}$, with $p$ in the parabolic. Write $p=mu$ in Levi and
radical factors. A contracting cocharacter value $c$ centralizes $m$. Therefore

$$
p^{-1}c^n p c^{-n}=p^{-1}m(c^n u c^{-n})\longrightarrow p^{-1}m.
$$

The left side lies in $J$, so $p$ lies in $J$. The proof uses the cocharacter
of the chart and the joint convergence theorem on the dynamic radical.

Now let $A$ denote the common embedded Levi on the inducing side. Set
$k=zwz^{-1}$ and $n=z z_C(z_D\alpha_M(z))^{-1}$. The fixed-class equation is
$kn=d\in P_D$. Conjugation by $n^{-1}$ takes $A$ into $A$, by the ordinary
conjugation square and the two identities moving a Levi element across the
chart origin. Consequently $k A k^{-1}\subseteq P_D$. Apply the closed subgroup
argument with $p=w^{-1}$ and $J=z^{-1}P_Dz$ to obtain $k\in P_D$. Hence
$n\in P_D$. Apply the argument again with $p=n$ and $J=A$ to get $n\in A$.
This supplies the origin parameter in `Transport`, which contradicts the
nonleading hypothesis.
