# Swan conductors in the two completions at a point of a cover

`Langlands.Henniart.Laumon.coverCompletionSwan` proves `CoverCompletionSwanStatement`.
It compares the Swan conductor computed over `E = pointCoverCompletionField cx τ s` inside
`F^sep`, for `F = κ_x((t))`, with the one computed using the completion datum at `y`.
[Statement](CoverCompletionSwan.md)

The topology supplied by `localTopologicalData` makes the base inclusion `F → E`
continuous. The hypothesis on the valuation rings then lets
`exists_pointCoverCompletion_semilinear` identify `E` with the Laurent series field of the
datum at `y` by an isomorphism preserving the valuation relation, together with a compatible
isomorphism of separable closures. This is the completion comparison in Serre,
*Local Fields*, II §3. [Completion comparison](CoverCompletionUpperRamificationProof.md)

The ramification groups are transported along the resulting Galois conjugation, so
`ladicSwan_eq_of_semilinear` gives the same Swan conductor through the new completion.
[Swan transport](LadicSwanSemilinearTransport.md)

The lemma `pointCoverCompletionHom_eq_comp_semilinearAutCongr` factors the original action map
through this conjugation `γ`, the Galois isomorphism `φ_y` of the datum at `y`, and the inclusion
of its decomposition group. Thus the representation on `Gal(F^sep/E)` is the pullback along
`φ_y ∘ γ` of the restriction to that decomposition group. The map defining the slope summands
is `γ = φ_y⁻¹ ∘ (φ_y ∘ γ)`. Applying `ladicSwan_comp_mulEquiv` along `φ_y ∘ γ` identifies the
result with the slope sum computed through `φ_y⁻¹` (Laumon 1987, (2.1.2.5)).
