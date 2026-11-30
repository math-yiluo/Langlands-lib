# Ramification index one over the ends of the projective line

The module `Langlands.Correspondence.Laumon.EndSplitRamification` specializes
`ramificationIndex_eq_one_of_forall_algHom_mem_range` (`SplitCurveRamification`) to a finite cover
`f : Y ⟶ ℙ¹` and a closed point `y` with `f y = endProjectivePoint κ e`:
`ramificationIndex_eq_one_of_forall_algHom_mem_endField` takes `H = endRing κ`, `F = endField κ`,
`Ω̄ = EndClosure κ = AlgebraicClosure (endGenericClosure κ)` and `φ = endStalkHom κ e`, whose
uniformizer condition is `not_map_maximalIdeal_le_sq`. The hypothesis asks that every
`κ(ℙ¹)`-embedding of `κ(Y)` into `Ω̄`, for every algebra structure compatible with `endStalkHom`,
takes values in the image of the end field.
