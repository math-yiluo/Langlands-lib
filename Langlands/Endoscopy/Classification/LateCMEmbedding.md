# Unitary embedding characters at nonsplit places

Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, Proposition 8.3.1, pp. 236–237, globalizes the groups together
with their embeddings. `LateCMEmbeddingStatement` treats the character
choice for such embeddings in the convention of `GlobalPacket.Unitary.Datum`.
It is a derived prescription result for the quadratic CM extension $E/K$.

Fix a sign $\kappa$ of square one. At every finite place of $K$ and every
choice of place of $E$ above it, a continuous upper character exists whose
restriction is trivial for positive sign and has kernel the local norm
image for negative sign. This local solvability assertion also applies to
split places, where that image is the full group.

For the global prescription choose a finite set $T$ of **nonsplit** places
of $K$. Any choice of upper characters there satisfying the same local
tests occurs as the exact components of the character of a global datum
with sign $\kappa$ and the CM involution. The datum includes unitarity,
conjugate inverse duality and the prescribed restriction on idele classes.
Outside the prescribed places the character is unramified everywhere in
the positive case and at all finite places unramified in $E/K$ in the
negative case. There is no hypothesis that $T$ contains every ramified
place. The result concerns embedding characters and makes no assertion
about ramification of higher-degree cuspidal blocks.

The construction combines the lower character of `LateCMBaseStatement`
with the extension on CM ideles in `LateCMPrescriptionStatement`. The
local norm subgroup is open, so the needed lower character at an extra
ramified prime can first be extended through a discrete quotient.
