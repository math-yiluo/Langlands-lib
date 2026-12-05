# The equivariance part of the finite-origin phase

Module `Langlands.Correspondence.Laumon.OriginPhaseEquivariance`.

| Declaration | Content |
| --- | --- |
| `homology_shift_intertwining_aux` | in a category with a shift and functors `H^{-1}`, `H^1` with `[2] ⋙ H^{-1} ≅ H^1`: a map of complexes intertwining actions, followed by an identification with a shift that intertwines actions, induces after `H^{-1}` and the degree shift a map that intertwines the induced actions |
| `localFourierOriginPhaseEquivariant_of_inputs` | `LocalFourierOriginPhaseEquivariant` (module `OriginPhaseParts`) holds if the chart comparison of every morphism `d : R(K)[-1] ⟶ Dj_! V` satisfies `IsLocalFourierChartEquivariant` |

## The proof of `localFourierOriginPhaseEquivariant_of_inputs`

Fix `σ`.
1. The hypothesis, applied to the specialization quotient `q`, gives a commutative square `sq`
   of special fibres and the equivariance of `Θ` for the shifted action `shiftedChartAction` of
   `T`.
2. `pointStalkAction_comp_pointComplexMap_pullback` (module `PointStalkActionNaturality`) turns
   this into the naturality of the stalk actions along the map of stalk complexes
   `pointComplexMap Λ m`.
3. `pointStalkAction_shiftedChartAction` identifies the action on the stalk of the shifted local
   vanishing cycles with the shift of the action defining `F^(0,∞')(V)`.
4. `homology_shift_intertwining_aux` combines the two after `H^{-1}`.

The equivariance of `Θ` is transported to the hypothesis of
`pointStalkAction_comp_pointComplexMap_pullback`, and the result is transported to the goal, with
`opaque_cast` and `opaque_app%` (`Langlands.Tactic.OpaqueExpand`). The terms involved come from
different elaborations of the same expressions. The abbreviations `pointStalkComplex`,
`shiftedChartAction` and the stalk actions are unfolded first.

## Sources

The equivariance of the chart comparison for the specialization quotient is supplied by
`LocalFourierChartFunctorialComparisonStatement`. This hypothesis extends the comparison of
Laumon, Lemme (2.4.2.1)(i) (G. Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), printed p. 162), from source
isomorphisms `π^*K ≅ V_![1]` to arbitrary source morphisms. The extension is needed here, since
the specialization quotient need not be an isomorphism: the constant first term of the
specialization triangle can be nonzero. Stalk naturality and shift compatibility then give the
equivariance of `d`. The degree of the local Fourier transform, `H^1` of the unshifted stalk of
the vanishing cycles, is that of Laumon's Définition (2.4.2.3) (printed p. 163).
