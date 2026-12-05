# The local Fourier transform `F^(∞,0')` of a Kummer character

## Statement

Let `k` be a finite field, `ℓ` a prime different from its characteristic, `ψ` an
additive character of `k`, and `χ ≠ 1` a character of `ZMod n` (for `n` with a
primitive `n`-th root of unity `ζ₀` in `k`), giving the Kummer sheaves `K_χ`. The main
theorem `localFourierKummerInfinityZero_isEquivariantlyIsomorphic` takes two
hypotheses:

- `LocalFourierChartComparisonStatement` (Laumon's Lemme (2.4.2.1));
- `FourierFiniteVanishingCyclesStatement` (Laumon's Proposition (2.3.2.1)).

Under these hypotheses, the degree-one nearby stalk defining `F^(∞,0')(K_χ(t))`, with
its action `localFourierNearbyStalkAction ℓ ψ .infinityZero (localFourierInput ℓ
(endKummerSheaf k ℓ n hζ₀ .infinity χ))`, is equivariantly isomorphic
(`IsEquivariantlyIsomorphic`) to `endGenericStalkAction k ℓ .dualZero
(endKummerGaussComplex k ℓ n hζ₀ .dualZero χ χ⁻¹ ψ)`, the generic stalk of
`K_χ(t') ⊗ G(χ⁻¹, ψ)` on the punctured trait at `0'` with its arithmetic action.
This is the second Kummer clause of `LocalFourierTameNearbyCharacterStatement`, in
exactly the form stated there. The theorem is a reduction: it proves the
equivariant identification from the two hypotheses and does not prove them.

## Contents

General lemmas on stalk actions at the lift of a rational point (section `Abstract`):

- `rationalStalk_isEquivariantlyIsomorphic_of_isIso`: a map `g : C ⟶ C'` of complexes
  on the strict special fibre that intertwines semilinear maps `act` and `act'` for
  every `σ`, and whose stalk at the lift of a rational point `x₀` is invertible,
  makes the degree `n` stalk actions of `act` and `act'` at `x₀` equivariantly
  isomorphic.
- `rationalStalk_isEquivariantlyIsomorphic_congr`: equal complexes with
  heterogeneously equal actions, read at equal rational points, have equivariantly
  isomorphic stalk actions.

On the identity chart of the end trait (section `IdentityChart`):

- `vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction`: let `T` be a
  system of vanishing-cycles maps on the identity chart satisfying
  `VanishingCyclesMaps.IsEquivariant`, and `B` a complex on the end trait whose
  special restriction has zero stalk at the geometric closed point. If the
  restriction of `B` to the punctured trait is `C[1]`, then the degree `-1` stalk at
  the closed point of `vanishingCycles B`, with the action of `T`, is equivariantly
  isomorphic to `endGenericStalkAction k ℓ e C`.

Geometry of the points used (section `Geometry`):

- `endClosedPoint_comp_endTraitToChart_eq_zeroSection`: the closed point of the end
  trait followed by the chart of the end is the origin.
- `endClosedPoint_comp_finiteFourierTargetTrait_zero`: the closed point of the finite
  target trait at `0` is the origin `(fourierOrigin k).left` of the line.
- `puncturedEndToTrait_dualZero_comp_finiteFourierTargetTrait`: the punctured trait
  at `0'` followed by the finite target trait at `0` is `puncturedEndToLine k
  .dualZero`.

The Kummer input (section `Kummer`):

- `kummerExtensionShift k ℓ n hζ₀ χ`: the shifted extension by zero `j_!K_χ[1]`
  from `𝔾_m` of the Kummer line, as a bounded constructible complex on the line.
- `kummerExtensionShiftObjIso`: its underlying complex is the shift of the ambient
  extension by zero of the Kummer line.
- `isZero_kummerExtensionShift_fourier_origin`: for `χ ≠ 1`, the Fourier transform of
  `j_!K_χ[1]` has zero fibre at the origin.
- `isZero_kummerFourierTarget_special`: for `χ ≠ 1`, the pullback of that transform
  to the finite target trait at `0` has zero special stalk at the geometric closed
  point.
- `puncturedEndExtensionIso`: the restriction to a punctured end trait of the ambient
  extension by zero from `𝔾_m` is the restriction from `𝔾_m`.
- `kummerInfinityRepresentative`: `j_!K_{χ⁻¹}[1]` is a `LocalFourierRepresentative`
  of `K_χ(t)` at `(∞,0')`; its restriction to the punctured trait at `∞` is
  `K_χ(t)[1]`, because the uniformizer at `∞` is `t = 1/x`.
- `kummerFourierTargetPuncturedIso`: for `χ ≠ 1`, the pullback to the punctured trait
  at `0'` of the transform of `j_!K_{χ⁻¹}[1]` (through the finite target trait at
  `0`) is `(K_χ(t') ⊗ G(χ⁻¹, ψ))[1]`.
- `localFourierKummerInfinityZero_isEquivariantlyIsomorphic`: the main theorem stated
  above.

## Proofs

`rationalStalk_isEquivariantlyIsomorphic_of_isIso` takes the isomorphism
`pointStalkCohomologyIsoOfIsIso` of stalk cohomology induced by `g`. It rewrites both
rational actions as point-stalk actions with the residue Galois map
(`rationalPointStalkAction_eq_pointStalkAction`) and applies
`pointStalkCohomologyIsoOfIsIso_equivariant`. The proof raises the heartbeat limit
to `1000000`. `rationalStalk_isEquivariantlyIsomorphic_congr` substitutes the
equalities, turns the heterogeneous equalities of actions into an equality of
functions, and concludes with `IsEquivariantlyIsomorphic.of_eq`.

`vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction` composes four
equivariant isomorphisms. The vanishing cycles of `B` are the third object of the
vanishing-cycles triangle `chartVanishingTriangle` (by
`rationalStalk_isEquivariantlyIsomorphic_congr`). The second morphism of that
triangle, from its second object to its third, has invertible stalk at the closed
point because the special restriction of `B` has zero stalk there
(`isIso_pointMap_vanishingTriangle_mor₂`). It intertwines
`nearbyCyclesTriangleAction` with the action of `T`, by
`nearbyToVanishing_semilinear_of_isAction` applied to the first condition of
`T.IsEquivariant`, so `rationalStalk_isEquivariantlyIsomorphic_of_isIso` applies.
The second object of the triangle with `nearbyCyclesTriangleAction` is
`chartNearbyCycles` with `nearbyCyclesAction` (again by the congruence lemma), and
`nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction` (module
`NearbyGenericStalk`) identifies its degree `-1` stalk with `endGenericStalkAction k ℓ
e C`.

The geometric lemmas are computations of ring maps. The closed point of the end
trait composed with the chart is the spectrum of a ring map out of `k[X]` sending
`X` to `0` and restricting to the identity on `k`, which is the zero section; the
lemma at `0'` follows by `finiteFourierTargetTrait_origin`. The last lemma compares
the two evaluation maps `k[X] → endRing k`.

`isZero_kummerExtensionShift_fourier_origin` identifies the fibre at the origin of
the transform with the shifted compact cohomology of the input
(`arithmeticFourierOriginFibreIso`). It rewrites the extension by zero of `j_!K_χ`
to the point as the extension by zero of `K_χ` along the structure map of `𝔾_m`,
whose compact cohomology vanishes for `χ ≠ 1`
(`isZero_arithmeticKummerCompactCohomology`). `isZero_kummerFourierTarget_special`
pulls this zero fibre back along the factorisation of the geometric closed point
through the origin. That factorisation comes from
`endClosedPoint_comp_finiteFourierTargetTrait_zero` and
`rationalStrictChartPoint_i_projection_assoc`.

`kummerInfinityRepresentative` composes the shift compatibility of pullback,
`puncturedEndExtensionIso`, and `endCoordinateKummerPullbackIso`, which writes the
pullback of `K_{χ⁻¹}` along the coordinate as the Kummer sheaf of
`χ⁻¹ ^ (-1) = χ` in the uniformizer at `∞`. `kummerFourierTargetPuncturedIso`
rewrites the composite of the punctured trait at `0'` with the finite target trait
as `puncturedEndToLine` and passes from the bounded constructible transform to the
ambient one. It then applies the Library's restriction of the Kummer Fourier
formula to the punctured end (`arithmeticKummerFourierEndIso`, for the character
`χ⁻¹ ≠ 1`), whose target character is `(χ⁻¹)⁻¹ ^ 1 = χ` in the uniformizer at `0'`.

The main theorem applies
`localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative` (module
`LocalFourierInfinityZeroTransfer`) to `kummerExtensionShift k ℓ n hζ₀ χ⁻¹` with the
representative `kummerInfinityRepresentative`. This gives a system `T` with
`T.IsSystem` and an equivariant isomorphism from the nearby stalk to
`finiteFourierTargetStalkAction ℓ ψ 0 T K`. That action is the stalk action on
`finiteFourierTargetVanishingCycles`, which is `vanishingCycles` on the identity
chart, by the congruence lemma. The proof concludes with
`vanishingStalk_isEquivariantlyIsomorphic_endGenericStalkAction`, using the
equivariance of `T` (second condition of `T.IsSystem`),
`kummerFourierTargetPuncturedIso`, and `isZero_kummerFourierTarget_special` for
`χ⁻¹ ≠ 1`.

## Source

Laumon (1987), Proposition (2.5.3.1)(ii), printed p. 165, states
`F^(∞,0')(K_χ(t)) ≅ K_χ(t') ⊗ G(χ⁻¹, ψ)` for a nontrivial Kummer character `χ`.
Its proof, printed p. 166, uses the Fourier transform of `j_!` of a Kummer sheaf on
`𝔾_m`, a Kummer sheaf of the inverse character tensored with a Gauss sum
((1.2.3.1) and (1.4.3.2)(iii)). It reads `F^(∞,0')` off the vanishing cycles at `0'`
of that transform through (2.3.2.1), (2.3.3.1) and (2.4.2.1). This module follows
that route for the input `j_!K_{χ⁻¹}[1]`, whose restriction at `∞` is `K_χ(t)`, with
the arithmetic actions. Laumon does not spell out why the vanishing cycles at `0'`
of the transform are its nearby cycles there. Here this is derived from the zero
fibre of the transform at the origin, which is the compact cohomology of `K_{χ⁻¹}`
on `𝔾_m` and vanishes because `χ⁻¹ ≠ 1`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
