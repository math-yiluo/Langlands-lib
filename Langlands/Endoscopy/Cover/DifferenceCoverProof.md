# From root tuples to the geometric character

`differenceCover` proves `DifferenceCoverStatement` assuming
`ComparisonRootsStatement`. The proof works for any cover datum on the
subtype of the root set whose labels are the underlying roots.

Equivariance and compatibility with negation identify the two stabilizers,
so the field units, pair units, symmetry and norm conditions agree with
those of the classical root. Restriction therefore preserves the character
laws and continuity. The character existence and uniqueness assertion then
follows from the assumed `CharacterFormulas`.

For a symmetric representative $\alpha$, tuple equivariance identifies the
conjugate of $x_\alpha$ with $x_{-\alpha}$. Its orbit map thus gives the
root value. For an asymmetric representative the map is the identity, and
the ratio of the two coordinates is already that value. Both coordinates
are fixed by the stabilizer of $\alpha$. These facts give membership in the
fibre product, and the prescribed coordinates give uniqueness.

`parts` associates to each signed orbit the set of ordinary Galois orbits
of its chosen root and the opposite root. Membership is equivalent to
equality in the signed quotient. This proves disjointness and shows that the
union consists of exactly the orbits of the root set. Equivariance of both
the tuple and the characters permits evaluating at the indicated roots.
The set has one member in the symmetric case. In the asymmetric case its
product is
$$
\chi_\alpha(x_\alpha)\chi_{-\alpha}(x_{-\alpha})
=\chi_\alpha(x_\alpha/x_{-\alpha}).
$$
Multiplying over the disjoint union proves `DifferenceCover.product`.

Finally, stability under negation and the inverse Galois action preserves
the complement of the transported roots. Apply the preceding results there.
Projection is the first coordinate of the lift, and `HasChiCharacter`
supplies the sign on the product. The tuple existence and the last equality
with the classical factor follow from `ComparisonRootsStatement`.
