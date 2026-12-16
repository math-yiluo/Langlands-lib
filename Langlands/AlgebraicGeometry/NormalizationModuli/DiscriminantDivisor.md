# The discriminant as a relative divisor

For a cover `q : Y ⟶ X` and a curve family `f : X ⟶ S`, `IsDiscriminantDivisor q f I`
requires `IsDiscriminantSheaf q I` and, for each positive integer $n$, that $I^n$
cut out an effective Cartier divisor flat and finite over $S$.
`existsUnique_discriminantDivisor` proves existence and uniqueness for an
`IsGenericallyEtaleCurveCover` over a Noetherian scheme. This gives finite flat
thickenings on the base curve of the cover, including the first two powers needed
to study products of ideals modulo a discriminant bound.

## Proof

The argument derives the divisor properties from the local equations and
étale locus in `NormalizationModuli.DiscriminantSheaf`. Smooth geometrically
connected fibres are geometrically integral. The generic point of each fibre
therefore belongs to the given dense open. This gives a generization in that
open for every point, within its fibre.

For a locally principal ideal whose support misses this open, restrict a local
equation to an affine chart over an affine open in the base. On every nonempty
field fibre of this chart the equation is nonzero. Indeed, a zero equation
would make the pulled back ideal zero there, whereas the generization property
persists under base change and supplies a point outside its support. On the
residue field fibre through a given prime of the chart the coordinate ring is a
domain by geometric integrality. The equation is thus regular on that fibre.
`relativeCartier_of_dense` applies the local equation criterion from
`Picard.LocalEquationCartier` to obtain both regularity on the total space and
flatness of the divisor over the base.

For finiteness, decompose a proper closed subset of an irreducible Noetherian
curve into finitely many irreducible closed sets. Each is minimal in the order
of nonempty irreducible closed subsets by the dimension bound, so equals a
closed singleton. Apply this to the support on each fibre. The closed immersion
embeds the set of points over a base point into that finite set. The composite
is proper and locally quasi-finite, hence finite by Mathlib's Zariski main
theorem.

Finally, each positive power has the same support and is generated locally by
the corresponding power of the discriminant equation. Both arguments apply to
every such power, and uniqueness follows from uniqueness of the ideal sheaf.
