# Chevalley points and root-field lattice translations

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Construction 6.1.17 and Proposition 6.1.22, printed pp. 205–208
(PDF pp. 236–239), Fact 6.5.1, printed p. 230 (PDF p. 261), and
Proposition 7.11.4, printed pp. 279–280 (PDF pp. 310–311). The
1 November 2024 corrections, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave these items unchanged.

The setting is building data `B : IntegerValuationBuildingData v G` for
a group `G` over a field `k` with a surjective integer valuation `v`
(`hv`) whose valuation ring is Henselian (`hH`). The apartment
`B.Apartment` belongs to the maximal split torus `B.S`.

## Chevalley points

KP call a point of the apartment of a quasi-split group a Chevalley
valuation if it comes from a weak Chevalley–Steinberg system relative
to the maximal torus `T = Z_G(S)` by Construction 6.1.17. By Lemma
2.9.14 and the proof of Proposition 6.1.22, these are the points that
come from the `k`-pinnings `(T, B, {X_a})` of `G` with torus `T`.

In the Library a `k`-pinning with Galois-compatible simple-root vectors
and maps, defined over a finite Galois extension `K/k`, is a
`GaloisCompatiblePinningData k K G`. Its unadjusted Chevalley point
`IntegerValuationBuildingData.chevalleyPoint` is defined in
`QuasiSplitChevalleyApartment` when the torus of the pinning represents
the centralizer of `B.S` and is a closed subgroup.

`IntegerValuationBuildingData.IsChevalleyPoint hv hH x` says that `x`
is such a point. Some finite Galois extension `K` of `k` in the same
universe and some `P : GaloisCompatiblePinningData k K G` exist, with
`(torusCentralizer B.i).IsRepresentedBy P.inclusion` and
`IsClosedSubgroup P.inclusion`, such that `B.chevalleyPoint hv hH P hj hjc = x`.
This is condition (4) of Proposition 7.11.4. It uses the unadjusted
point, not the adjusted point of Construction 6.1.18.

## The root-field lattice condition

For a relative root `a` let `ã` be an absolute root lifting it, and let
`k_ã` be the field of definition of `ã` (Notation 2.6.11). Fact 6.5.1
writes `v_a` for the positive generator of the value group of `k_ã`. It
does not depend on the lift. Condition (2) of Proposition 7.11.4 on
`v ∈ V(S)` reads `a(v) ∈ v_a ℤ` for every nondivisible relative root `a`.

`IntegerValuationBuildingData.IsRootFieldLatticeTranslation hv hH P hj w`
states this condition for a real cocharacter `w : V B.S`, with the
absolute roots of the torus of `P` over `K`. Let `s` be the factor
`torusCentralizerFactor B.i hj` of the inclusion of `B.S` through
`P.inclusion`. Take a relative root `a` of `B.i` such that no relative
root `c` has `2 • c = a`. Take an actual root `β` of
`(GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion` with
`s_K ≫ β = characterLattice.baseChange (algebraBaseMap k K) B.S a`.
Then `eval B.S a w` is an integer multiple of
`henselianValueStep hv hH (rootOrbitField k K P.inclusion β)`. Here
`rootOrbitField` (in `RootGaloisOrbits`) is the fixed field of the
Galois stabilizer of `β`, which is its field of definition. By
`henselianValueStep_spec` in `ChevalleyValueLattices`, the step is the
positive generator of the value group of the unique prolongation of `v`
to that field. With `v` normalized to `ℤ`, this step is the reciprocal
of the ramification index of the root field.

The condition quantifies over all lifts `β`. KP note that `v_a` is the
same for all of them. The torus of `P` splits over `K` and `B.i` is the
composite of `s` with `P.inclusion`. So
`mem_roots_iff_exists_splittingField_restriction` in
`AbsoluteRootRestriction` gives a lift of every relative root, and the
condition is not vacuous.

This module contains only the two definitions. It proves nothing about
them.
