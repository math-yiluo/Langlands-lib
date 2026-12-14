# Orbital descent under an algebra equivalence

`kpOrbitalDescent_equiv` proves `KPOrbitalDescent` for an algebra equivalence $i:B\simeq A$ of finite-dimensional algebras with their module topologies over a nonarchimedean local field. `kpOrbitalPullback` sends a test $f$ on $A$ to $f\circ i$ on $B$.

The inverse equivalence transports units, stabilizers and their coset spaces. Push all three measures forward along these maps. `OrbitalIntegrandTransport` gives compatibility and equality of the integrals, since the maps intertwine conjugation. Applying the integrability comparison to tests pulled back in the other direction gives convergence for every test on $B$. The adjoint characteristic polynomial and Lie rank are invariant under the equivalence, so regularity and the normalizing discriminant agree.
