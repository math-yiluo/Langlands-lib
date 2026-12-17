# From Galois values to a cocycle on the cover

Let $L/k$ be finite Galois and write $U=\operatorname{Spec}L$ over
$\operatorname{Spec} k$. Denote the map on spectra induced by $\sigma$ by
$u_\sigma$. For a group scheme $G$ over $k$, `exists_cocycle` takes values
$z_\sigma\in G(U)$ satisfying
$$z_{\sigma\tau}=z_\sigma\,u_\sigma^*z_\tau$$
and constructs a natural cocycle with $\xi(1,u_\sigma)=z_\sigma$.
This is the passage from the finite Galois cocycle in the realization of a
twisted point to the transition functions for an fppf torsor.

`graphsColimit` reindexes the finite Galois decomposition of the double
product using `Descent.galoisIndexEquiv`. Comparing the two projections
identifies its components with the graphs $(1,u_\sigma)$. The coproduct
formula `FppfCoproduct.sections_bijective` for the sheaf represented by $G$
gives a map $d:U\times_k U\to G$ whose restrictions are the $z_\sigma$.
Pullback along $(a,b)$ defines $\xi(a,b)$ and gives naturality.

For the cocycle equation, `graph_ext` pulls back the covering sieve of
graphs along $(a,b)$ and applies separation of the represented target.
This allows an equality of maps to be checked where $b=u_\sigma\circ a$.
Applying the argument twice to three lifts reduces the calculation to
$b=u_\sigma\circ a$ and $c=u_\tau\circ b$. Since
$u_\tau\circ u_\sigma=u_{\sigma\tau}$, the equation
$\xi(a,c)=\xi(a,b)\xi(b,c)$ is the pullback by $a$ of the given identity.
