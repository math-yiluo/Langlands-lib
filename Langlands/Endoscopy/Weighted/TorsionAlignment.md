# Preserving rationality in the connected centralizer

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 151–152, chooses an integral representative of the torsion point
in unramified descent. The 15 May 2006 manuscript of *L’endoscopie
tordue n’est pas si tordue, intégrales orbitales*, §5.3(iv), p. 60,
constructs a transporter for the torsion point. The adjoint torus
calculation below is an additional argument to transport the unipotent
factor at the same time.

Let $S$ be the maximal torus of `TorsionPosition`, containing the torsion
point $\epsilon$. Write $T$ for the centralizer of its geometric points
in the ambient group (`axis`). This subgroup is Galois stable by
naturality of the point map. Given a subgroup $C$, the data
`AdjointCoordinates` consist of equivariant homomorphisms on $T$ to
finitely many groups `RootOrbitUnits` with simultaneous surjectivity
and common kernel centralizing $C$. For the intended connected
centralizer of $\epsilon$, these are the simple root coordinates, grouped
by Galois orbit. Their existence is a hypothesis here.

The transporter $x$ has $x^{-1}\sigma(x)\in T$. Its orbit map is locally
constant because $x$ is defined over a finite extension whose fixing
subgroup is open. Thus the image of the discrepancy in each coordinate
is a locally constant cocycle. Apply `RootOrbitUnits.hilbert90` in every
coordinate to obtain $b_i$ with cocycle $b_i^{-1}\sigma(b_i)$. Lift their
tuple to $a\in T$ and put $y=xa^{-1}$. Then

$$
y^{-1}\sigma(y)=a\,(x^{-1}\sigma(x))\,\sigma(a)^{-1}
$$

has all coordinates equal to one. It centralizes $C$, while $a$ commutes
with $\epsilon$, so the two conjugators give the same torsion point.
This is `Transport.align`. Consequently `Transport.align_fixed` sends
every Galois-fixed element of $C$ to another Galois-fixed point by such
a conjugation, retaining the unramified unit condition on the torsion
factor and its rationality for the central cocycle. The corrected
conjugator itself may be defined over the separable closure.
