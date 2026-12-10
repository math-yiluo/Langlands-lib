# Unnormalized operators and blockwise induced maps

Module `Langlands.Representation.NormalizedIntertwining.SubblockUnnormalizedComparison`.

## Composition with chart-constant maps

`RationalFamily.postcompChart` and `RationalFamily.precompChart` compose a rational
presentation with a family of maps `E t` (after) or `D t` (before) whose compact
restriction is given by one linear map `e` or `d` of compact charts, independent of `t`.
The denominator is unchanged and the chart numerators are composed with `e` or `d`, so
polynomiality of the chart numerators is preserved.

## The comparison theorem

`unnormalized_inducedBlockMap_cross_eq` compares presentations `U` of `M(σ, π, ·)` and
`U'` of `M(σ, π', ·)` (in the sense of `IsUnnormalizedPresentation` for one Haar measure)
through blockwise maps `a i : π_i → π'_i`: for every parameter `t`,

`U'.den(t) · Ind(a ∘ σ⁻¹) ∘ U.num(t) = U.den(t) · U'.num(t) ∘ Ind(a)`.

This is an identity of cleared numerators, so it holds also where the denominators vanish.

## Proof

Postcompose `U` with `Ind(a ∘ σ⁻¹)` and precompose `U'` with `Ind(a)`; the compact charts
of the induced block maps are the fixed maps `compactBlockMap`, so both composites are
rational families with the same source and target. Choose a point `s₀` in the chamber
where both integrals converge (`exists_inversionChamber` for the larger of the two
convergence bounds); the chamber is open. There both presentations are regular and their
values are the convergent integrals, which agree through the induced maps by
`intertwiningIntegral_inducedBlockMap`. `RationalFamily.cross_eq_of_eventuallyEq` (the
identity theorem for the analytic coordinates) extends the cleared identity to every
parameter.
