# Detecting a rank-one pole on a constituent

The proof of (5) in Mœglin–Waldspurger, vol. 1, III.2.4, p. 331,
passes from a pole of an unnormalized rank-one intertwining operator
to a pole on a constituent of the restricted inducing representation.
The argument following (7) on p. 332 uses the reverse passage.
`RankOneOrdersStatement` isolates this analytic step on fixed models
with one complex parameter transverse to the rank-one wall.

For a family $A(z):V\to W$ assume that each scalar coefficient
$\ell(A(z)x)$ is meromorphic on $\mathbb C$. Here $\ell$ is an algebraic
linear functional. `OrderBound A n` means that every coefficient has
order at least $n$ at zero, allowing infinite order. `HasPole A` means
that some coefficient has negative order there. The definitions use
punctured germs, so the choice of a value at a pole is immaterial.

Take finitely many such families $B_j(z):X_j\to Y_j$, surjective
projections $p_j:V\to X_j$ and maps $q_j:W\to Y_j$, $e_j:Y_j\to W$
with $\sum_j e_j q_j=1$. Suppose that for each $j,x,\ell$ the identity
$$
\ell(q_j A(z)x)=\ell(B_j(z)p_j x)
$$
holds in some open neighborhood, for example in a common region of
convergence of the intertwining integrals. The statement concludes that
the two scalar germs at zero agree, that every order bound on $A$ is
equivalent to the same bound on all $B_j$, and that $A$ has a pole
exactly when some $B_j$ does. Identifying the projections and comparing
the convergent integrals are separate inputs.
