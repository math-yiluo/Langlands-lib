# Polarized cap models at closed points

`ClosedPolarizedCapsStatement` combines the fibre calculation in
`ChevalleyPolarizedCaps` with the comparison in `RationalCapPoint`. It
isolates the closed point case of the exterior action used by Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.4–7.5, pp. 117–118
and 122–124, and §7.7, pp. 129–130. The kernel test comes from the Tate
sheaf and the affine radical in §7.1.4, pp. 111–112.

Let K be an algebraic closure of a finite field of characteristic different
from ℓ. Over a separated finite type K-scheme S with Noetherian underlying
space, take a smooth quasi-compact separated commutative group P of
relative dimension d, a projective Y over S, and an action with affine
stabilizers. The input square presents W as the product of P and Y over S.
The conclusion supplies both cartesian squares for the action and an
invertible geometric action b on the pullback of the relative compact
cohomology A of Y. This choice precedes the pairing and the choice of point.

Write H for `relativeHomology` of P in dimension d. For a pairing ω on
ordinary degree −1 of H assume that at every K-point r the group fibre
is geometrically connected and admits an abelian scheme B of dimension e
over K with a geometric Chevalley quotient map π to B. Require that for
every ample line bundle on B some twist comparison gives a nonzero
e-th Chern power. The remaining condition is `HasRationalRadical` for
the fibre square and π. It requires the relative trace comparison,
the homology push along π, and a realization of ω on the fibre. Its
left kernel must equal the kernel of the map obtained by comparing the
ordinary stalk with that at Spec K and applying the stalk of the composite
of the homology comparison and push. This equality is required for every
proof of integrality used in the residue comparison. Integrality follows
from the rational point.

Then at each closed point x, `HasPolarizedCapModelAt` holds for the cap
integral of b and ω. This means there is a surjection onto a vector space V
with kernel the radical, and `HasCapProductModel` for that same surjection.
In particular the total ordinary stalk is a linear retract of a product
with a free exterior module, the projector commutes with the generators,
and each generator has a lift acting by the specified cap operator on
the retract. The result uses only the radical part of polarizability.
It leaves the comparison at nonclosed points and the geometric top Chern
power test separate.
