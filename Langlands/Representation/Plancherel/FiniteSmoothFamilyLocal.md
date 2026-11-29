# Local criteria for finite smooth families on a finite torus

A finite smooth family on the compact torus `J → Circle` is a finite sum
`z ↦ ∑ f_i(z) v_i` with smooth scalar coefficients `f_i` (smooth after
composition with the exponential cover `finiteTorusExp`) and fixed vectors
`v_i`. This module shows that the property is local.

## Bumps

`torusDistSq c z` is the squared Euclidean distance `∑_j |z_j - c_j|²`
computed in `ℂ^J`. It is smooth after composition with the exponential
cover, and its sublevel sets `{torusDistSq c · < δ}` form a neighborhood basis
at `c` (`exists_torusDistSq_lt_subset`). Composing it with
`Real.smoothTransition` gives `exists_torusBump`: a nonnegative smooth bump
equal to `1` on an open neighborhood of `c`, with closed support inside a
given open neighborhood `O` of `c`. A bump times a function smooth on `O` is
smooth on the whole torus (`isSmoothFiniteTorusFunction_bump_mul`).

## Gluing

`mem_finiteSmoothFamilies_of_locallyEq`: a function that agrees near every
point with some finite smooth family is a finite smooth family. The proof
chooses a bump at every point, extracts a finite subcover of the compact
torus from their neighborhoods where the bumps equal `1`, and normalizes the
finitely many bumps by their sum, which is at least `1` everywhere. The
resulting finite smooth partition of unity glues the local families.
`mem_finiteSmoothFamilies_of_locally` is the variant in which each local
expansion has coefficients that are only smooth on the neighborhood; they are
cut off by a bump before gluing.

## Locally smooth operator families

`IsLocallySmoothFamily T`, for an operator family `T : (J → Circle) → V →ₗ[ℂ] W`,
says that near every point, for every fixed input `x`, the vectors `T z x`
have a finite expansion in fixed vectors with coefficients smooth on that
neighborhood. Such a family maps finite smooth families to finite smooth
families (`IsLocallySmoothFamily.apply_mem_finiteSmoothFamilies`). The notion
holds for constant families, and is stable under composition on either side
with a fixed linear map, under composition of two families, and under
reindexing by an integer torus monomial `finiteTorusMonomial a`.

`isLocallySmoothFamily_of_locallyRegular`: in Laurent unitary coordinates `e`
of the unramified characters, an operator family that near every point
equals `d⁻¹ N` for a polynomial numerator `N` and a regular function `d`
nonvanishing on that neighborhood is locally smooth. This is the local
counterpart of `unitaryRegularOperator_mem_finiteSmoothFamilies` in
`UnitaryRegularOperatorSections`, which needs one denominator nonvanishing on
the whole unitary torus.

`isSmoothFiniteTorusFunction_regular_comp` and
`isLocallySmoothFamily_of_locallyRegular_comp` are the same statements along
an arbitrary parameter map `κ : (J → Circle) → unramifiedCharacters ν` whose
character evaluations `z ↦ (κ z) g` are smooth: every regular function is
then smooth along `κ`, and a family that is locally `d(κ z)⁻¹ N(κ z)` is
locally smooth. The parameter map need not come from coordinates of the
same unramified characters, for example a map from the torus of one Levi
model to the unitary characters of another presentation of the same Levi.

## Provenance

The bump and partition-of-unity arguments are standard. The statement is used
for operators that are regular only locally on the unitary torus, such as
normalized intertwining operators near each unitary parameter, applied to
smooth sections as in Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, §VI.3 (sections `c̃(s, ω) q_ω`).
