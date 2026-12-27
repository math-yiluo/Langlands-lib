# Reading the pinned Lie coordinates by conjugation

This is an internal construction for the Lie factor in the descent of Waldspurger, §5.4. Let $T$ be the stabilizer torus, $K/F$ the geometric Galois extension, and $L/F$ a Galois subextension splitting both $T$ and the pinned torus. The geometric coordinates $A$ identify the pinned cocharacters with those of $T_K$ and carry the Weyl comparison. Start with a Lie splitting $p$ at the given rational vector.

`LieGeometricCoordinates.Conjugated` records a morphism $j$ from $T$ to the group and an isomorphism $c$ from $T_K$ to the geometric pinned torus. The inverse point identification in $p$ must be induced by $j$, and conjugation by the very element $p.g$ must realize $c$ under the two inclusions. The cocharacter $A.ident(y)$ followed by $c$ must equal $y$. Existence of such data is an input.

`LieTorusTwist.chart_value` evaluates a character on arbitrary geometric points using its pairings with the cocharacters. For a pure tensor $z\otimes\nu$ this is the character value $z^{\langle\chi,\nu\rangle}$. Surjectivity of coefficient evaluation for the split torus and tensor induction extend this calculation to all points by multiplicativity.

`Conjugated.pin_value` applies the conjugation identity to the point obtained by inverting the lattice chart. The pullback of each pinned character by $c$ has the requisite pairing, by compatibility on cocharacters and the pairing of the pinned root datum. The chart calculation and the extension identity for the descended coordinates now give all the pinned character values simultaneously. Given a rational chamber and the torus property of $T$, `Conjugated.splitting` uses this comparison in `LieGeometricCoordinates.splitting` to produce the pinned splitting over the chosen field $L$.
