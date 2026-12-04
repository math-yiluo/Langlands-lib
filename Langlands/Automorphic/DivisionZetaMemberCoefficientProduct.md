# A factorizable coefficient with a prescribed archimedean factor

In the proof of Corollary 13.8 of Godement and Jacquet, *Zeta Functions
of Simple Algebras*, LNM 260 (1972), printed pp. 180–181, the global zeta
integral is computed for a coefficient of the automorphic representation
that factors as a product of local coefficients. This module constructs
such a coefficient inside a closed irreducible summand `T` of
`L²([G]) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)`, for
`G = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)` and the
canonical right action. Its archimedean factor is the diagonal
coefficient of an arbitrary vector of a given archimedean model.

## Local occurrences

`DivisionZetaFiniteOccurrence hG T hT p` bundles a complex vector space
`V`, an admissible irreducible representation of the local points
`G(F_p)` on it, and a nonzero linear map `V → T` intertwining it with the
right action of the local factor at `p`.
`nonempty_divisionZetaFiniteOccurrence` proves that such data exist at
every finite place `p`, by the finite-place factor occurrence theorem
`finitePlaceFactorOccurrence`.

## Statement

Fix a local occurrence at every finite place, compact open subgroups
`U p` of `G(F_p)` and a finite set `S` of finite places.
`DivisionZetaMemberCoefficientProductStatement` assumes three things.
For `p ∉ S`, the fixed space of `U p` in the local model has dimension
one. Every adelic point lies in `U p` for all but finitely many `p`. The
tail projection `tailProjection U P S` onto the vectors of `T` fixed by
`U p` for all `p ∉ S` is nonzero. Let `σ` be an irreducible
representation of the archimedean points on a Hilbert space `H`, and let
`f : H → L²([G])` be a linear isometry with values in `T` that
intertwines `σ` with the right action of the archimedean factor. Then for
every `v ∈ H` there are functionals `ψ p`, vectors `w p` and `x, y ∈ T`
with the following properties:

- `ψ p (w p) = 1`, and the rank-one operator `v ↦ ψ p (v) w p` is smooth
  of finite rank;
- for `p ∉ S` this operator is the action of the normalized indicator of
  `U p` for Haar measure on `G(F_p)`;
- for every adelic point `a`,
  `⟨y, R(a) x⟩ = (∏ᶠ p, ψ p (ρ p (a_p) (w p))) · ⟨v, σ(a_∞) v⟩`.

The finite product has finite support, because the local factor equals
one when `a_p ∈ U p` and `p ∉ S`.

## Proof

`divisionZetaMemberCoefficientProduct` proves the statement. The
one-dimensional fixed spaces outside `S` give normalized rank-one
operators that agree with the compact averages there
(`exists_rankOneData`). Since the summand is irreducible, the local
occurrences separate operators (`occurrencesSeparate`). The isometry `f`
gives a norm-preserving operator form `τ` of `σ`, topologically
irreducible, with a nonzero bounded intertwiner into `T`. The unit-space
isotypy theorem `unitAction_isotypy` identifies `H` isometrically, and
compatibly with `τ`, with the space `M` of vectors fixed by the unit
projection `Q` built from these rank-one operators. Let `I v ∈ M` be the
image of `v`, put `x = I v` and `y = Q† (I v)`.
`unitSpace_adelic_coefficient_product` writes `⟨Q† x, R(a) x⟩` as the
finite-support product of the local coefficients times
`⟨x, R(a_∞) x⟩`. The isometry identifies the last factor with
`⟨v, σ(a_∞) v⟩`. So two summands with equivalent archimedean components
can use the same archimedean vector.
