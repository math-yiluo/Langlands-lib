# Extending normalized entries along a gallery

`SameLeviFamily.HasNormalizedEntryAt K π J r P Q s₀` asks whether the
operator from \(P\) to \(Q\) admits a holomorphic representative at
\(s_0\) in the compact picture. The representative must agree with
\(r_{Q\mid P}(s)^{-1}J_{Q\mid P}(s)\) on some open set \(O\) whose
closure is a neighborhood of \(s_0\). This is the condition from
`SameLeviFamily.IsNormalizedValue` for a single ordered pair, with
the value left unspecified. It allows a choice of \(O\) for each pair.

## From single entries to one family

`IsNormalizedValue.entry` restricts an existing family.
`RegularQuotientAt.entry` uses analytic scalar multiplication wherever
the denominator is analytic and nonzero and the operator is holomorphic.
`HasNormalizedEntryAt.diagonal` uses the constant identity maps if the
unnormalized diagonal acts by the identity on a dense open set and the
diagonal scalar is identically one.

For finite \(S\), `isNormalizedValue_iff_entries` proves that the selected
`normalizedValue` is a normalized value exactly when all the entries on
\(S\times S\) admit such representatives. Choose the representatives
independently and set the family to zero outside \(S\times S\).
To intersect two of the open sets, apply
`mem_closure_inter_of_subset_closure` at every point sufficiently close
to \(s_0\). The closure of their intersection still contains a neighborhood
of \(s_0\). Finite induction gives one common open set, whose closure can
serve as the neighborhood in `IsNormalizedValue`. This proves existence.
Unfolding `normalizedValue` then gives the assertion about the selected
family because extension by zero leaves the specified entries unchanged.

## Splitting at a wall

`LeviParabolic.HolomorphicEntryAt.comp` expands the first operator on a
flat section. It applies the second operator to each flat term of that
expansion and reindexes the resulting finite double sum. The coefficients
are products of analytic functions. The neighborhood used in the expansion
may depend on the input section.

Suppose \(P,Q,R\) form a triple for which the unnormalized operator from
\(P\) to \(R\) factors through \(Q\) on an open set whose closure contains
a neighborhood of \(s_0\), and the scalars factor for all parameters.
`HasNormalizedEntryAt.comp` composes representatives and intersects their
open sets with the one for the operator identity. On this intersection the
two quotients compose to the required quotient by multiplicativity of
inversion in \(\mathbb C\), with \(0^{-1}=0\) in Lean. The value at a pole
or zero is obtained from the holomorphic representative.

`isNormalizedValue_of_adjacent` assumes a finite chamber set with
`ChamberDistance`, diagonal and adjacent extensions, `ScalarAdditiveOn`
at every parameter, and the unnormalized product on a dense open set
for each distance-additive triple whose first step has length one.
Induction on distance splits off that first step and applies the composition
lemma. The finite-set criterion then gives a simultaneous normalized value.
The proof works in the full normed parameter space, including at intersections
of walls, provided the adjacent extensions hold there. Proving regularity of
those adjacent entries and proving the product identities are separate
analytic and geometric problems.
