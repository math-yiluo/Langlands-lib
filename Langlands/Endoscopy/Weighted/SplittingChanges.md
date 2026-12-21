# Products of splitting changes

Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, pp. 7–8, retain the symmetric orbits in the
formula for the change of splitting invariant. This module gives a
cocycle calculation for the disappearance of the asymmetric pairs.

For a complex $C$, `splittingChanges` is the group of locally constant
cocycles in the kernel of its differential. Assuming local constancy
suffices for regularity, adjoining a second component $1$ gives a cycle.
Pairing with a fixed dual cycle is then a homomorphism `pairChange`, so
it respects finite products. It kills boundaries. `Coroot.change` puts
the [symmetric inversion product](RootOrbitChange.md) in this group
using local constancy of the connecting cocycle.

For two distinct opposite orbits `AsymmetricCoroot` uses all embeddings
of the root field to index one orbit. The other uses the inverse
cocharacters. For a field unit $x$, take the product $u$ of the
cocharacters on the negative members of the first orbit, each evaluated
on its embedding of $x$. Equivariance reindexes the product under
$\sigma$. In $u^{-1}\sigma(u)$ the unchanged signs cancel. A positive
member whose inverse image is negative contributes the cocharacter and
a negative member whose inverse image is positive contributes its
inverse. This is exactly `inversionProduct`. Each cocharacter lies in
the kernel, so the full cycle is the boundary of $u$. Local constancy
follows from the action on the tuple used to form $u$. This proves
`AsymmetricCoroot.pair_change` for an arbitrary choice of positive signs.
