# Field data for the quadratic Weil model

Let $F$ have characteristic zero, $d$ be a nonsquare and $E=F(\omega)$ with
$\omega^2=d$. This module realizes the field conditions of Langlands and
Shelstad, *On the definition of transfer factors*, §§2.2 and 2.5 in the
coordinate of the elliptic example of §1.1.

`signIso` identifies the signs with the group of $F$-automorphisms of $E$.
An automorphism sends $\omega$ to one of its two conjugates, and its value
there determines it. Transporting the sign action gives `fieldSign` on both
integer lattices. The point of a norm-one element is rational for this action
since conjugation of that element is inversion. `fieldA_data` verifies the
$a$-datum with value $2\omega s$ at $2$ and its negative at $-2$, for every
$s\in F^\times$.

For any nonzero weight, the stabilizer is trivial and the stabilizer up to
sign fixes exactly the scalar units. For the latter assertion the proof
identifies a fixed unit using the kernel of the Hilbert map. The root norm
at a scalar is equivalent to the ordinary norm condition by
`isRootNorm_scalar_iff`, since the sign-reversing automorphism is conjugation
and $y\bar y$ is the image of the norm of $y$. Thus a character satisfying
`EllipticSL2.IsChi`, taken at $2$ and inverted at $-2$, satisfies the full
field-side `IsChiDatum`. The Galois equation follows from
`IsChi.conjugate`. Continuity, when supplied for the character, passes to
these data by continuity of inversion.
