# Proof of transport for embedded endoscopic Levis

`Langlands.Endoscopy.MW.leviTransport` proves `LeviTransportStatement`.
The argument applies conjugation to the commutants of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.4, pp. 62–63, keeping the embeddings used in I.4.11 (1)–(3), p. 95.

Conjugation by \((x,1)\) acts as conjugation by \(x\) in the matrix
factor and fixes the Weil coordinate. It transports the dual fiber and
the set of elements of that fiber commuting with the full subgroup.
Matrix conjugation is continuous and fixes the identity. Applying it
and its inverse to connected components therefore gives equality of
the transported connected fixed centers. The same conjugation identifies
their centralizers by transport of the commutation equations.

`DatumLevi.transport` conjugates the subgroup and its continuous section.
Connectedness follows by taking the continuous image of the dual fiber,
and the centralizer description of this fiber follows from the preceding
equalities. An embedded Levi is determined by its subgroup since every
other field is a proposition. Thus inverse conjugation gives the inverse
of `transportEquiv`, and composition gives `autAction` for a fixed datum.

The reverse group is the intersection of the ambient L-group with the
commutant of the connected fixed center. Both factors transport as
required. To treat the twisted space, translate by the parameter using
`reverse_space_iff` from `ReverseLeviProof`. The ambient central factor
in the transported parameter lies in the reverse group, since the fixed
center lies in the ambient dual. This factor cancels in the membership
test. Conversely, for a fixed datum the space determines the group by
translation. Intersecting the group with the endoscopic subgroup recovers
the original embedding by `reverse_intersection`.

When the reverse dual is connected, use the parameter as twist and the
elliptic restriction constructed in `ReverseLeviProof` to form a reverse
pair. Conversely, a pair supplies connectedness. Conjugating the embedded
Levi transports the reverse dual, the smaller datum subgroup and the
parameter modulo the smaller center. In the other direction the subgroup
condition in a pair equivalence already recovers the conjugation of
embedded Levis.

An element in the kernel of the outer action agrees on the entire
endoscopic dual with conjugation by one element of this dual. In
particular the two conjugations agree on each connected fixed center,
hence give identical reverse groups and identical embeddings. Finally,
compose with the inverse of a fixed pair equivalence to identify all
transports between two pairs with the stated coset of the stabilizer,
using the composition and inverse laws of `PairEquivalenceProof`.
