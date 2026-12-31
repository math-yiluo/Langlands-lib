# Interpolation after tensoring with a Galois lattice

This module derives a lattice version of the unit interpolation in
`AdelicTorusScalars`. Let $G=\operatorname{Gal}(E/F)$ and let $D$ be a
finite free integral lattice with action $\delta$ of $G$. Fix a coordinate
isomorphism $e:D\simeq\mathbb Z^I$. The local map `tAt` on the tensor of
adelic units with $D$ uses the conjugate projection on units and $\delta(g)$
on $D$. The local Galois action `tAct` combines the action on units
with $\delta(d_p(\tau))$. The integral condition at a finite place is
membership in the image of `tInc`, induced by the inclusion of valuation
units in the chosen completion followed by its embedding.

For an abelian group $A$, `tuple` identifies $A\otimes D$ with $A^I$ at
index $g$ using $e\delta(g^{-1})$. For any linear map $f:A\to B$, applying
$f\otimes\delta(g)$ and reading the tuple at $gh$ gives the same result as
reading it at $h$ first and applying $f$ coordinatewise (`tuple_map`). The
proof checks this on pure tensors and extends by addition. The formula for
$f\otimes 1$ follows by taking the identity element of $G$.

The tuple formula reduces injectivity of `tInc` and joint injectivity of
`tAt` to the corresponding properties on units. `eventually_tAt` follows
by tensor induction from integrality of each projected unit almost
everywhere. To prove `tAt_glue`, use the tuple at $g$ to read the given
value at $(p,g)$. Local equivariance becomes scalar equivariance for each
coordinate, and integral values give coordinates in the image of `uInc`.
Interpolate these coordinates by `uAt_glue` and invert the tuple at the
identity. The same formula then recovers the original values.

The coefficient groups and the cocharacter lattice use the same universe as the fields, with scalar ring `Z` the corresponding lift of the integers.
