# Idèle insertion at a unique place above a finite place

`Langlands.Stabilization.Ordinary.Local.FullPlaceInsertionStatement` supplies
the individual place maps for the norm comparison motivated by Arthur,
*A stable trace formula III*, §8, pp. 121–122. The global and local Galois
groups agree there because the completion algebra at each distinguished
place is a field.

Let $E/F$ be a Galois extension of number fields with group $G$, and $M$
an integral $G$-module. A `FullPlace M` consists of a finite place $v$
of $F$, a place $w$ of $E$ over $v$ with a proof of uniqueness, and a
module isomorphism $q:d^*M\to E_w^\times$ for the decomposition map
$d:\operatorname{Gal}(E_w/F_v)\to G$. The coefficients are written
additively. Since $d$ is surjective, the following maps are $G$-equivariant.

* `inclusion` uses $q$ and inserts a unit of the field $E_w$ in the
  $w$-coordinate of the idèles $J_E$, with $1$ elsewhere.
* `projection` reads the $w$-coordinate and applies $q^{-1}$.

Projection after insertion at the same place with the same coordinates
is the identity. Projection at a different $w'$ after insertion at $w$
is zero, for any choice of the two coordinate isomorphisms.

Let $I$ be a family of local relative class formations, one per residue
characteristic. Suppose a family $c$ of global degree-two classes satisfies
`FundamentalClass.LocalCompatibility` with $I$. A class $a\in H^2(G,M)$
is `Normalized` at the given place if its restriction along $d$ followed by
$q$ has invariant $1/[E_w:F_v]$ modulo $\mathbb Z$. There is exactly one
such $a$. Every such class satisfies `Langlands.Tate.IsTateClass` and maps
to $c_{E/F}$ under inclusion followed by $J_E\to C_E$.

This last assertion follows from local compatibility by injectivity of
restriction along $d$. To compare two places using a common $a$, one also
needs the two normalizations to agree under the chosen identifications.
