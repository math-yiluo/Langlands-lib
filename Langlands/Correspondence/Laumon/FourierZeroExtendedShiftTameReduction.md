# Tameness at infinity of the transform of `j_!F[1]`, reduced to the chart comparisons

`FourierZeroExtendedShiftTameReductionStatement` derives `FourierZeroExtendedShiftTameStatement`
(module `LocalFourierExchangedDoubleTransformReduction`) from six hypotheses. The theorem
`fourierZeroExtendedShiftTameReduction` proves the reduction.

## The statement

Laumon (1987), (2.5.5), printed pp. 168–169, second case. Let `k` be a finite field, `ℓ` a
prime different from its characteristic, and `ψ` a nontrivial additive character of `k` with
values in \(\overline{\mathbf Q}_{\ell}\). Let `F` be a lisse sheaf on `𝔾_m` that is tame at the
origin and whose restriction to the punctured trait at `∞` has all slopes `< 1`. Then the
restriction of `𝓗⁻¹(𝓕ψ(j_!F[1]))` to the punctured trait `η_∞` is tame.

The six hypotheses are:

* `InfiniteFourierTargetMonodromyStatement` (SGA 7 XIII (2.1.4); Laumon (1987), (2.3.3.1),
  printed p. 161): the generic monodromy at infinity of the transform is identified, compatibly
  with the Galois actions, with the stalk of its nearby cycles on the target trait at infinity,
  degree by degree.
* `InfiniteFourierGmSingularPointsStatement`: the singular points of `𝔾_m` on the chart at
  infinity are the images of `(0, ∞')` and `(∞, ∞')`, and the image of `(0, ∞')` is one of them.
* `LocalFourierZeroInfinityGlobalStalkStatement` (Lemme (2.4.2.1) (i), printed p. 162): the
  stalk at `(0, ∞')` of the global vanishing cycles of the kernel of `j_!F[1]` is
  `F^(0,∞')(F|η₀)` in degree `-1`, compatibly with the Galois actions.
* `LocalFourierChartComparisonStatement` (Lemme (2.4.2.1)), used at the pair `(∞, ∞')`.
* `LocalFourierTameVanishingStatement` ((2.5.3), printed pp. 165–167): among other things, for
  a tame `V` the wild inertia acts trivially on `F^(0,∞')(V)`.
* `LocalFourierInfinityInfinityVanishingStatement` ((2.5.4), printed p. 167): `F^(∞,∞')(V)`
  vanishes when all slopes of `V` are at most `1`.

The stationary phase, Proposition (2.3.3.1) (iii), printed p. 161, enters through the theorem
`fourierInfinityStationaryPhase` (module `StationaryPhaseProof`), not as a hypothesis.

## The proof

Laumon's argument: by the stationary phase the generic monodromy at infinity of the transform is
the product of the stalks of the vanishing cycles of the kernel at `(0, ∞')` and `(∞, ∞')`; by
Lemme (2.4.2.1) these are `F^(0,∞')(F|η₀)` and `F^(∞,∞')(F|η_∞)`; the second vanishes by
(2.5.4), and the first is tame by (2.5.3). The Lean proof follows this route, with
`K = j_!F[1]`.

1. **The stalk at `(∞, ∞')`.**
   `nonempty_infinityInfinityGlobalStalk_iso_of_chartComparison` applies the chart comparison
   at the phase `(∞, ∞')` to the representative `zeroExtendedShift_puncturedInfinityIso`. It
   identifies degree `-1` of the stalk at `(∞, ∞')` of the global vanishing cycles of the
   shifted kernel with `F^(∞,∞')(F|η_∞)`: pulled back along the strict point, the comparison
   becomes an isomorphism with the local vanishing cycles of the unshifted kernel shifted by
   `[2]`, and degree `-1` of a shift by `[2]` is degree `1`, the degree in which
   `localFourierStalk` is defined.
   `isZero_infiniteFourierChartStalk_infinityInfinity_of_slopes` concludes, from (2.5.4) and
   `isZero_infiniteFourierChartStalk_infinityInfinity`, that this stalk of the chart vanishing
   cycles is zero in degree `-1` when all slopes of `F|η_∞` are at most `1`.
2. **Restriction to `(0, ∞')`.** `exists_stationaryPhase_isIso_zeroInfinity_of_isZero` takes a
   system `S₀` from `fourierInfinityStationaryPhase`, together with the stalk product for the
   lisse open `𝔾_m` (`isAdicLisseSheaf_zeroExtendedShift`). By
   `isIso_homology_infiniteFourierStalkRestriction_zeroInfinity`, the restriction from the
   nearby stalk at infinity to the stalk at `(0, ∞')` is then an isomorphism in degree `-1`.
3. **Identification with `F^(0,∞')`.** `isTameEndLisse_infinityEndLisseSheaf_of_isZero` composes
   three identifications:
   - the nearby description of the generic monodromy;
   - this restriction, which is equivariant by `zeroInfinityStalkRestrictionIso_comm` and
     `localFourierGlobalStalkAction_zeroInfinity_eq`;
   - the equivariant stalk comparison at `(0, ∞')`.

   Composed through `exists_localFourierZeroInfinityIdentification_of_restriction`, they give a
   linear isomorphism from the field monodromy of `𝓗⁻¹(𝓕ψ(K))|η_∞` to `F^(0,∞')(F|η₀)` that
   intertwines the Galois actions.
4. **Tameness.** `isTameEndLisse_of_localFourierZeroInfinityIdentification` transfers the
   triviality of the wild inertia on `F^(0,∞')(F|η₀)`, from (2.5.3), along this identification.
   It uses `IsLocalFourierStalkIdentification.representation_apply_eq_self` and
   `fieldMonodromyRepresentation_puncturedEnd_apply`; the latter states that the monodromy
   representation acts by `fieldMonodromy`.
5. **The stated sheaf.** The lisse sheaf `infinityEndLisseSheaf` of `𝓕ψ(K)` in degree `-1` has
   the same underlying sheaf as `lineEndCohomologyFunctor` at `∞` in degree `-1` applied to
   `gmFourierZeroExtendedShift`. `isTameEndLisse_of_iso`, applied to the identity of that
   sheaf, finishes the proof.

The slope hypothesis of the statement is strict (`< 1`), while (2.5.4) needs only `≤ 1`; the
proof uses the inclusion of the first condition in the second.
