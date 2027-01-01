# Comparison of Iwasawa heights and grade actions

`Facet.heightLaw` proves [the four comparisons in `HeightLawStatement`](FacetHeightLaw.md)
by applying [`heightLaw_of_hecke`](FacetHeightHecke.md). The two local
fields may lie in different universes. The common data include the
residual group \(Z\) at \(v\) and its actions on the grades.

## The Hecke inputs

In each field `heckeFormulaReduction` computes the height probability
on a translate of the grade kernel. The orbit identities `heckeOrbit`
reduce the average to Iwahori orbits, `iwahoriIndex` gives the indices
for normalizing the averages, and `bernsteinRealization` realizes the
Hecke action on the Bernstein module. The result at height \(H\) is
the coefficient at \(H\) of `Transport.formula` for any admissible
indices. The proof applies this reduction separately in the two field
universes. It uses `heckeIndex` to obtain indices in the first field
and `iwahoriWeylLift` to lift a motion in the second.

## Volumes and joint probabilities

[`Inherited.At.volume_eq`](FacetVolumeFactor.md) compares the compact
volumes with each special compact assigned volume one. For a residual
group at a position \(x\), its volume factor is the order of its image
on all grades divided by the square root of the size of the depth-zero
grade at \(x\). The volume in either field is the factor for \(Z\)
divided by the factor for the common reduction at the special base.

For graded translations with the same grade maps and central height
parameter, the same indices work in both Hecke formulas. This proves
equality of the fibre laws. Multiplication on the right by compact
elements with matching grade actions preserves the match. These are
the steps `fibreLaw_translation_of_hecke` and `fibreLawStatement_iff`.

For an inclusion, [`outerMass_of_inputs`](FacetHeightLawAssembly.md)
averages over the joint image on all inner grades and the indicated
enclosing grade. `inclusionImage` identifies the two images, and
`kernelRefinement` in each field reduces the conditional height laws
to those on cosets of the grade kernel. Keeping the second component
of the joint image fixed at \(\sigma\) gives the enclosing action law.
The identity inclusions give the ordinary action law by `outerMass_refl`.

## Translated probabilities

The prescribed translations need only carry the geometric bounds from
\(v\) to \(v'\) and have the prescribed central heights.
`Inherited.Parabolic.mass_eq_of_hecke` takes the grade maps induced by the
first translation. It uses the lifted motion and a representative of
the residual factor to construct a translation in the second field
with the same pullbacks of the target filtrations. The central height
and bounds put this representative in the prescribed coset by
`At.coset_iff`, so the substitution preserves the normalized mass.

Matching compact actions on the source grades preserve equality of
these pullbacks. `Indexes.of_sameFiltrations` transfers the indices,
so the two Hecke formulas give equal coefficients on matching fibres.
Averaging over the common image of \(Z\) on the source grades gives
the translated probability at each \(H\).
