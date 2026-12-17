# Realizing prescribed geometric data

`realize_geometric` proves the object assertion of
`TorsorRealizationStatement`. Write $\Omega=\bar k$. From a twisted point
$(m,z)$, `finite_data` gives a finite Galois extension $E/k$ in $\Omega$,
a point $p\in X(E)$ and values $c_\sigma\in G(E)$ lifting the data in
the sense that $\pi^*p=m$ and $\pi^*c_{\rho(g)}=z(g)$. Here
$\pi:\operatorname{Spec}\Omega\to U=\operatorname{Spec}E$ and $\rho$
is restriction of automorphisms.

To prove the crossed identity for $c$ over $E$, lift two automorphisms of
$E$ to $\Omega$ and precompose the claimed identity with the epimorphism
$\pi$. By `restrict_square` this gives exactly `value_mul` for $z$.
`exists_cocycle` from `Graphs` thus gives a natural cocycle $\xi$ with
$\xi(1,u_\sigma)=c_\sigma$, where $u_\sigma$ is the map of spectra.
The same cancellation argument gives $c_\sigma\cdot u_\sigma^*p=p$
from $z(g)\cdot g(m)=m$.

`point_equation` first checks $\xi(a,b)\cdot b^*p=a^*p$ for the two
projections of $U\times_k U$. By `Cocycle.galoisPair_ext` it suffices
to precompose with each Galois graph, giving the preceding equality.
Pullback along the map with components $a,b$ gives the general case.
Now `realize` from `Families` constructs the quotient object with a
section $x$ over $U$, image $p$ and transitions $\xi$.

Naturality of the map to $X$ gives `pull_point`. The difference cocycle
of $x$ on $(1,u_{\rho(g)})$ pulls back to the twist of $\pi^*x$ at $g$
by naturality and the restriction square (`pull_twist`). Simple
transitivity identifies that difference with $c_{\rho(g)}$. Thus $\pi^*x$
has exactly the requested point and twist.
