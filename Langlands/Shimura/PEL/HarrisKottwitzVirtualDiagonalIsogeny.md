# Comparison with the diagonal up to isogeny

Write $F=K[\gamma]$ for the field of a regular rational entry in a division algebra $A$. Fix a virtual reference and a splitting $I$ of its diagonal projector. A `DiagonalIsogeny` from a variety $B$ with $F$-action is an isomorphism in the rationalized category from $B$ to the image of $I$ intertwining the given action with `diagonalAction`.

`nonempty_diagonalIsogeny` assumes that $[F:\mathbf Q]=2\dim B$ and that at one invertible prime $\ell$ the condition `TateRange` holds for one element of $F$ acting on $B$ and on the ambient reference. This condition says every rational Tate map intertwining those two endomorphisms lies in the image of the scalar-extended homomorphism map.

The proof uses regular Tate frames for $B$ and the reference. In these coordinates the inclusion of $F$ into $A$ intertwines right multiplication. By `diagonalFrame` its composite with projection is bijective. The projection commutes with the field action by the idempotent splitting identities. The projected intertwiner theorem therefore yields a rational homomorphism respecting all of $F$ and inducing a Tate isomorphism. Its rational inverse gives the asserted isogeny comparison.

This argument derives the comparison from the linear algebra of the diagonal and Tate descent. It leaves the range hypothesis available for a Frobenius calculation on a CM model.
