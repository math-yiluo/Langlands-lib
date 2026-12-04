# Recentring a genuine cuspidal segment

A genuine cuspidal segment presentation `Δ` (`KPCuspidalSegment`) records a base `ρ`,
the real number `s` with `ν_ρ = ν ^ s`, a first index `a` and a number `k` of positions;
its member at index `i` is the real determinant twist `ρ ν ^ (s (a + i))`. The segment
`[a, b]_ρ` of Kaplan, Lapid and Zou, Definition 7.1 (printed p. 1082), is the same set
of representations as `[a - j, b - j]_{ρ ν_ρ ^ j}` for any integer `j`. This module records
this change of base for the members of the segment: the base may be moved to any member,
with the first index shifted accordingly. Weak equivalence of segments (Definition 7.3,
printed p. 1082) is then reduced to a comparison of first members.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `KPCuspidalSegment.recenter Δ i`: the presentation with base the member of `Δ` at
  index `i`, the same rank, real number `s` and number of positions, and first index
  `-i`. Its cuspidal data are those of `Δ` transported by the twist: irreducibility
  (`kpRealPowerTwist_isIrreducible_iff`), quasicuspidality
  (`isKPQuasicuspidal_realPowerTwist_iff`) and the reducibility exponent `s`
  (`IsKPReducibilityExponent.realPowerTwist`). The lemmas `recenter_rank`,
  `recenter_start` and `recenter_length` record its rank, first index `-i` and number of
  positions by definition.

- `KPCuspidalSegment.lineClass_recenter`: the class at integer coordinate `j` on the
  cuspidal line of `Δ.recenter i` is the class at coordinate `j + a + i` on the line of
  `Δ`, where `a` is the first index of `Δ`.

- `KPCuspidalSegment.support_eq_image_Ico`: the support of `Δ` is the image under
  `Δ.lineClass` of the integers `j` with `a ≤ j < a + k`.

- `KPCuspidalSegment.recenter_support`: `Δ.recenter i` has the support of `Δ`.

- `KPCuspidalSegment.isWeaklyEquivalent_of_first_members`: two segments `Δ` and `Δ'`
  with the same cuspidal rank and the same number of positions are weakly equivalent
  (`KPCuspidalSegment.IsWeaklyEquivalent`) when the member of `Δ` at index `0`,
  transported along the equality of ranks, is weakly equivalent
  (`IsKPWeaklyEquivalent`) to the member of `Δ'` at index `0`.

## Proof

The twist by `ν ^ (s j)` of the twist by `ν ^ (s (a + i))` of `ρ` is isomorphic to the
twist by `ν ^ (s (j + a + i))` (`kpRealPowerTwistAddIso`), which gives
`lineClass_recenter`. The support of `Δ` is the support of its interval from `a` with
`k` positions, which is the image of `[a, a + k)` by `interval_support_eq_image_Ico`. For
the recentred presentation the support is the image of `[-i, -i + k)` under its line
classes, that is the image of `[a, a + k)` under the line classes of `Δ` after the
translation `j ↦ j + a + i`. For weak equivalence, the two presentations `Δ.recenter 0`
and `Δ'.recenter 0` have the supports of `Δ` and `Δ'`, the common first index `0`, the
same number of positions, and bases the members at index `0`.
