# The local Fourier transform at `(∞,0')` as vanishing cycles of the global transform

## Statement

Let `K` be an arithmetic bounded constructible complex on the affine line and `V` a
lisse sheaf on the punctured trait at `∞`, with a representative
`e : LocalFourierRepresentative ℓ K V .infinityZero`: an isomorphism from the
restriction of `K` to the punctured trait at `∞` to `V[1]`. The main theorem
`localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative` takes two
hypotheses:

- `LocalFourierChartComparisonStatement` (Laumon's Lemme (2.4.2.1));
- `FourierFiniteVanishingCyclesStatement` (Laumon's Proposition (2.3.2.1)).

Under these hypotheses it gives a system `T` of vanishing-cycles maps on the identity
chart of the target trait, satisfying `VanishingCyclesMaps.IsSystem`, with the
following property. The degree-one nearby stalk defining `F^(∞,0')(V)`, with its
action `localFourierNearbyStalkAction ℓ ψ .infinityZero (localFourierInput ℓ V)`,
is equivariantly isomorphic (`IsEquivariantlyIsomorphic`) to the degree `-1`
stalk at `0'` of the vanishing cycles of the Fourier transform of `K`, with the
action of `T`. That action is the abbreviation `finiteFourierTargetStalkAction ℓ ψ 0 T K`.
The theorem is a reduction: it proves the equivariant identification from the two
hypotheses and does not prove them.

The corollary `localFourierInfinityZeroNearby_isEquivariantlyIsomorphic` is the case
`K = zeroExtendedShift k ℓ F`, the extension by zero of `F[1]` for a lisse sheaf `F`
on `𝔾_m` with an isomorphism `a` from its restriction at `∞` to `V`, with the
representative `zeroExtendedShiftInfinityRepresentative ℓ F V a`.

## Contents

Equivariant isomorphisms:

- `IsEquivariantlyIsomorphic.symm`, `IsEquivariantlyIsomorphic.trans` and
  `IsEquivariantlyIsomorphic.of_eq`: the relation `IsEquivariantlyIsomorphic` of
  `LocalTameFourier` is symmetric and transitive, and equal families of
  endomorphisms are related by the identity.

Rational points:

- `isEquivariantlyIsomorphic_rationalPointStalkAction_of_eq`: equal rational points
  give equal stalk actions, so the degree-`n` actions are equivariantly isomorphic.
- `rationalPointStalkAction_eq_of_isZero`: let `S` and `S'` be two systems of
  vanishing-cycles maps satisfying `VanishingCyclesMaps.IsEquivariant`. Let `x₀` be
  a rational point at whose lift `rationalStrictChartPoint x₀ hx₀` the special
  restriction of the strict pullback of `B` has zero stalk. Then the stalk actions
  of `S` and `S'` on the vanishing cycles of `B` at `x₀` are equal.

The point at infinity of the finite chart:

- `finiteFourierInfinityPoint_comp_fst`: the point `(∞, a)` of the finite chart
  projects to the section at infinity over the closed point of the target trait.
- `disjoint_range_finiteFourierInfinityStrictPoint`: the geometric point `(∞, s̄)`
  of the strict special fibre maps into `D × A'` outside the open `A × A'`, the
  image of the open immersion of the compactification
  `fourierProjectionCompactification`.
- `isZero_finiteFourierChartKernel_pointStalk_of_disjoint`: the special restriction
  of the finite chart kernel `B_K[1]` (`finiteFourierChartKernel`) has zero stalk at
  every point whose image in `D × A'` misses `A × A'`.

The transfer:

- `finiteFourierTargetStalkAction ℓ ψ a T K`: the action through `T` on the
  degree `-1` stalk at `a` of the vanishing cycles of the transform of `K`, on the
  identity chart of the target trait.
- `localFourierNearbyStalkAction_isEquivariantlyIsomorphic_global`: for every phase
  `φ`, let `Θ` be an invertible chart comparison satisfying
  `IsLocalFourierChartEquivariant` for a global system `S` and a local system `T`.
  Then the degree-one nearby stalk defining `F^φ(V)` is equivariantly isomorphic to
  the degree `-1` stalk of the global vanishing cycles at the image of the closed
  pair, with the action `localFourierGlobalStalkAction ℓ ψ φ S K`.
- `localFourierGlobalStalkAction_infinityZero_isEquivariantlyIsomorphic`: at
  `(∞,0')` the image of the closed pair in the global chart is the point `(∞, 0)` of
  the finite chart (`localFourierGlobalPoint_infinityZero`). The global stalk action
  is therefore the stalk action at `(∞, 0)` on `finiteFourierChartVanishingCycles`.
- `finiteFourierInfinityStalkAction_isEquivariantlyIsomorphic`: let `S` and `S'`
  be systems on the finite chart at `a` that both satisfy
  `VanishingCyclesMaps.IsEquivariant`. Separately, let `(S', T, t)` satisfy the
  comparison `IsFiniteFourierStalkComparison` of Proposition (2.3.2.1) for `K`.
  That predicate requires the vanishing of the kernel cycles on the affine part
  of the special fibre, compatibility with the triangle exchange `t`,
  invertibility of the stalk restriction `finiteFourierStalkRestriction` (from
  the target stalk to the finite-chart stalk), the intertwining of the actions of
  `T` and `S'` by the map it induces, and naturality in `K`; it does not include
  the equivariance of `S'`. The proof uses the invertibility and the
  intertwining.
  Then the degree `-1` stalk action of `S` at `(∞, a)` is equivariantly isomorphic
  to `finiteFourierTargetStalkAction ℓ ψ a T K`. The kernel has zero special
  stalk at `(∞, s̄)`, so the two equivariance hypotheses identify the actions of
  `S` and `S'` there.
- `localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative`: the
  main theorem stated above.
- `localFourierInfinityZeroNearby_isEquivariantlyIsomorphic`: its case `j_!F[1]`.

## Proofs

`rationalPointStalkAction_eq_of_isZero` applies `pointStalkAction_congr` of
`LocalFourierStalkCanonicity`. The action maps of `S` and `S'` agree after
pullback to the point by `VanishingCyclesMaps.map_act_eq_of_isZero`, whose
hypothesis is the vanishing at the point of the pulled-back special term. That
term vanishes because the Galois automorphism of the strict special fibre fixes the
point up to the Galois automorphism of the strict residue field
(`rationalStrictChartPoint_galois`). The pullback comparison of this square carries
the vanishing at the point to the vanishing after the Galois pullback.

`disjoint_range_finiteFourierInfinityStrictPoint` follows from
`rationalStrictChartPoint_i_projection` and `finiteFourierInfinityPoint_comp_fst`.
These factor the image of `(∞, s̄)` through the section at infinity
`ProjectiveLine.infinity`. The range of that section is the complement of the
affine chart (`ProjectiveLine.range_infinity`). The open immersion of the
compactification is the affine chart precomposed with the isomorphism
`fourierPlaneIsoRelativeLine`.

`isZero_finiteFourierChartKernel_pointStalk_of_disjoint` writes the pulled-back
kernel as one derived pullback of the shifted extension by zero, through
`leftDerivedUpperStarComp`. It then applies
`isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek` of
`ProEtaleZeroExtensionDisjointPullback`.

`localFourierNearbyStalkAction_isEquivariantlyIsomorphic_global` composes the
equivariant isomorphism `localFourierNearbyComparisonIso` of `LocalFourierNearby`
from the nearby stalk to the local Fourier stalk with the inverse of the
equivariant isomorphism `localFourierChartStalkIso` of
`LocalFourierChartStalkTransfer`.

In `finiteFourierInfinityStalkAction_isEquivariantlyIsomorphic` the systems `S` and
`S'` act in the same way at `(∞, s̄)` by `rationalPointStalkAction_eq_of_isZero`,
since the kernel has zero stalk there. The comparison
`IsFiniteFourierStalkComparison` provides an invertible map
`finiteFourierStalkRestriction`, from the stalk of the target vanishing cycles
`finiteFourierTargetVanishingCycles ℓ ψ a K` at the special point of the trait at
`a` to the stalk of the finite-chart vanishing cycles at `(∞, s̄)` over `a`. It
also provides the intertwining equation for the actions of `T` and `S'`. The
degree `-1` cohomology of this map is the equivariant isomorphism.

The main theorem takes the global system `S`, the local system, the exchange and
the comparison `Θ` from `LocalFourierChartComparisonStatement` for the
representative `e`. It takes `S'`,
`T` and the comparison for `K` from `FourierFiniteVanishingCyclesStatement` at
`a = 0`, where the special point of the trait at `0` is `0'`, and applies the
finite-cycle lemma at `a = 0`. The three transfer lemmas are then composed by
transitivity.

## Source

Laumon (1987), Proposition (2.5.3.1), printed p. 165, computes the local Fourier
transforms of the trivial and Kummer characters. Its proof, printed pp. 166–167,
reads `F^(∞,0')` off the vanishing cycles at `0'` of the global Fourier transforms of
the constant sheaf and of `j_!` of a Kummer sheaf on `𝔾_m`. The identifications used are Lemme (2.4.2.1)(ii),
printed p. 162, with the degree convention of Définition (2.4.2.3), printed p. 163,
and Proposition (2.3.2.1)(iii), printed p. 160. This module carries out that
identification compatibly with the arithmetic actions, for any lisse `F` on `𝔾_m`.
Laumon identifies the actions without comment. Here the global system of
Lemme (2.4.2.1) and the system of Proposition (2.3.2.1) are chosen independently.
They are compared at `(∞, s̄)`, where the global kernel has zero stalk.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
