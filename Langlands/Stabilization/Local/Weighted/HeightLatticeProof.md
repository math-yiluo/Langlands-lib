# A full lattice for the twisted height

`heightLatticeLaws` gives integer and real coordinates for the height
parameter used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.6, p. 197.

Apply `rationalImageIntegerDual` to a realized valuation, restrict to
the characters fixed by the twist, and multiply by $-\log q$, where
$q$ is the residue cardinality. This additive map agrees with
`twistedLog` on the valuation of every point by the valuation formula
for `localHeight`. Surjectivity of the valuation projection shows that
the map lands in the height image. Every height has a representative
point, so the map onto this image is surjective.

By `rationalReductiveImage_free_finite` the domain is finitely generated
over $\mathbb Z$. Its image is therefore finitely generated. The height
group is torsion free as a subgroup of a real function space, hence free
over $\mathbb Z$. Send a basis to the integral basis of the span of
the standard real basis. This gives the desired additive equivalence.

Finally, compose an additive map on the heights with the inverse
equivalence. Prescribe its values on the integral basis as values
of a real-linear map on the corresponding real basis. Equality on
the lattice follows by integer basis extensionality, and uniqueness of
the extension by real basis extensionality.
