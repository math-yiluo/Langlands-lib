# The constant term of a convergent Borel Eisenstein series on a central cover

`borelWeylSection` restricts a section translated by a rational inverse
permutation to an orbit of the lifted adelic upper unitriangular group.
`HasSummableBorelMajorants` asks for a real summable bound on the norms of the
individual terms, uniform on each compact subset of the cover.

The comparison `borelConstantTerm_genuineEisensteinSeries` works over a
number field with compact additive adelic quotient. The cover has continuous
multiplication, compact neighborhoods, and central kernel killed by a positive
integer. The continuous upper unitriangular lift lies over the subgroup
inclusion and agrees with the rational splitting and every block lift. For a
continuous section invariant under the rational Borel and the lifted adelic
block radicals, the theorem uses the summable majorants and a covolume-one
additive adelic Haar measure. It gives integrability in each inversion-entry
chart and identifies the block-average constant term with the finite sum of
intertwining integrals.

Continuity of the Eisenstein sum follows from the uniform bounds on compact
neighborhoods. Its rational left invariance follows from the right action on
the rational Borel cosets. The block-average comparison therefore replaces the
iterated constant term by the integral on the full upper unitriangular box.
Bruhat reindexing writes the summands in each cell as rational minus translates
of the corresponding Weyl section. The lifted conjugation law and left
invariance under the block lifts give the adelic plus invariance required to
unfold that cell.

A summable majorant on the compact image of a box containing the fundamental
domain bounds the absolute periodization of each Weyl section. The domain has
mass one. The single-cell change of domain gives an integrable minus-group
restriction, and its inversion-entry chart transports the measure and
integrand to those of `borelIntertwiningIntegral`. The finite Weyl sum can then
be integrated term by term. This is the unfolding in Kazhdan–Patterson,
*Metaplectic forms*, Proposition II.1.2, proof, printed p. 110.
