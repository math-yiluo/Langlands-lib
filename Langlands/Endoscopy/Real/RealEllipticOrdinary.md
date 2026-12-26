# Ordinary cohomology of a compact elliptic torus

Let $T=(\mathbb C^\times)^{m+1}$ with $\sigma(u)_i=\overline{u_i}^{-1}$. The namespace `EllipticCohomology.Ordinary` computes the ordinary group

$$
H^1(\mathbb R,T)=\{b:b\sigma(b)=1\}/\{u/\sigma(u):u\in T\}.
$$

The quotient uses the first-coordinate convention of [twisted elliptic cohomology](RealEllipticCohomologyStatement.md). Replacing $u$ by $\sigma(u)$ gives the convention $\sigma(u)/u$ for changes of conjugator, as expressed by `classOf_eq`.

## Sign representatives

`signEquiv` is the multiplicative equivalence from sign tuples to ordinary classes induced by the inclusion of signs. A sign tuple in the boundary subgroup is trivial by positivity of each norm. Conversely, take a cycle $b$ and choose $u_i^2=b_i$. The cycle condition makes $b_i$ real, so each coordinate of $b/(u/\sigma(u))$ has square one. This proves surjectivity. The lemma `signEquiv_eq` characterizes the representatives of each resulting class.

## Comparison with the two-term complex

Projection onto the first component takes twisted cycles to ordinary cycles and carries each twisted boundary to the ordinary boundary of the same element. It induces `forget`. On the sign and circle coordinates of `comparison`, the map keeps the sign class. `sectionSigns` splits it by adjoining the identity point to the unique sign representative. By [surjectivity of the twisted comparison](RealEllipticCohomologyProof.md), the kernel is exactly the image of `geometric`, the classes contributed by real torus points. Thus the section describes one part of the twisted cohomology group.

## Pairing

Transporting [the sign pairing](RealEllipticLabelStatement.md) along `signEquiv` gives `pairing`, an isomorphism from ordinary cohomology to the character group of the dual signs. For any [normalized twisted pairing](RealEllipticPairingStatement.md), `pairing_forget` proves

$$
P(\mathrm{normalClass}(s,0),p)=\mathrm{pairing}(\mathrm{forget}(p))(s).
$$

Here zero denotes the additive weight, written `1` in the multiplicative weight group. The proof reduces the twisted class to its sign and circle coordinates and uses the sign normalization and symmetry. `opposite_eq` compares the reciprocal and inversion convention at zero weight and identity point using `Normalized.opposite_eq`. These results concern the indicated restrictions of the pairing. They impose no identification between an ordinary geometric orbit and a twisted one.
