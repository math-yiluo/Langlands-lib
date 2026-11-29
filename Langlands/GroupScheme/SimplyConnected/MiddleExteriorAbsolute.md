# The middle exterior Tits class after extension of the split chart

`SpecialLinearTitsCocycle.middleExteriorOnRefinedChart` forms the middle
exterior representation of the special-linear chart after extending its
coefficient field. For a chart of size `2 * (m + 1)` this is the exterior
power in degree `m + 1`.

Let `K ⊂ L ⊂ M` be a tower with `L/K` normal. For a subgroup `H` of
`Gal(L/K)`, suppose the supplied matrices realize the discrepancy of the
chart over `L` on every test scheme and at every cover point. The
discrepancy is conjugation by the evaluated matrix for automorphisms in
`H` and inverse transpose followed by conjugation by the evaluated
matrix for automorphisms outside `H`. Under these hypotheses,
`SpecialLinearTitsCocycle.middleExterior_intertwines_refine_coverMap`
gives the intertwiner from the refined representation to its Galois
twist. It restricts the automorphism to `L`, takes the inverse of the
corresponding middle exterior lift and extends the matrix entries to `M`.

`SpecialLinearTitsCocycle.titsObstructionValue_middleExterior` assumes
that `L/K` is finite Galois, `M` is a separable closure of `K`, and
`F ⊂ L` is quadratic over `K`. The matrices `c.x` of the unitary
cocycle must realize the two discrepancy formulas for the same chart
with `H = Gal(L/F)`. The coroots of the absolute pinning must generate
its cocharacter lattice over the integers. The chosen weight must be
star-fixed, have multiplicity one and be maximal in the sense that any
occurring weight above it equals it.

The proof identifies the twisted fixed matrices over the separable
closure with the image of the finite descended matrix algebra. This
image spans the full matrix space over the separable closure.
`TitsMaximalWeight` identifies the Tits class with the Brauer class of
this fixed algebra, and `MiddleExteriorDescent` identifies that class
with the discriminant class of the same unitary chart.

The complementary exterior basis signs come from Knus–Merkurjev–Rost–Tignol,
*The Book of Involutions*, (10.25), printed p. 126 (PDF p. 149).
`MiddleExteriorCocycle` derives the determinant factor set from the wedge
pairing and the cocycle law. The fixed-algebra construction of the
discriminant is (10.28), printed p. 128 (PDF p. 151). Its interpretation as
the middle Tits class for the special unitary group of that algebra with
involution is given in §27.B, printed p. 378 (PDF p. 401).
