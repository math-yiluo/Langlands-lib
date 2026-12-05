# The two parts of the finite-origin phase

Module `Langlands.Correspondence.Laumon.OriginPhaseParts`.

`IsLocalFourierOriginPhase` (module `LocalFourierComparison`) consists of the data `h, h₀, V, c,
t, θ` and the conditions `IsTraitSpecializationTriangle`, `IsLocalFourierChartExchange` and
`IsChartVanishingShift`. It ends with a conjunction under the local definitions
- `q`, the shifted specialization quotient `K_T[-1] ⟶ Dj_! V`;
- `Θ = localFourierChartComparison … q t θ`;
- `m`, the stalk map at the closed pair;
- `d`, the induced map from `H^{-1}` of the stalk of the global vanishing cycles to the stalk
  defining `F^(0,∞')(V)`.

| Declaration | Content |
| --- | --- |
| `LocalFourierOriginPhaseIso` | the first conjunct: `d` is an isomorphism |
| `LocalFourierOriginPhaseEquivariant` | the second conjunct: `d` intertwines `localFourierGlobalStalkAction` with `localFourierZeroInfinityAction` for every `σ` |
| `isLocalFourierOriginPhase_of_parts` | the conditions on the data and the two conjuncts give `IsLocalFourierOriginPhase` |

The two definitions copy the text of the local definitions and of the conjuncts of
`IsLocalFourierOriginPhase`. They are definitionally equal to the conjuncts, but they are
elaborated in this module, so their terms carry different auxiliary proofs and instance paths.
`isLocalFourierOriginPhase_of_parts` therefore closes the conjunction with `opaque_cast`
(`Langlands.Tactic.OpaqueExpand`). The kernel checks the identification with the derived functors
and their comparison isomorphisms as parameters.

The split lets the two parts be proved by separate theorems: `localFourierOriginPhaseIso_of_inputs`
in `OriginPhaseIso` and `localFourierOriginPhaseEquivariant_of_inputs` in
`OriginPhaseEquivariance`. Proving both in a single declaration takes much longer to check.
