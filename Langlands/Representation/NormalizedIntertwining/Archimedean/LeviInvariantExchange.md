# Exchanging the two radicals for a Levi-invariant function

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviInvariantExchange`.

`integral_exchange_leviInvariant`: let `μ` be an additive Haar measure on `F` (and `μT` a
σ-finite Haar measure on `Fˣ`, which enters only the proof, through the Levi measures
`borelHaar μT μ`), and let `Θ` be measurable on `GL_N(F)` and invariant under left translation
by the block Levi `M` of `B`. If `(k, x) ↦ Θ(w⁻¹ u_{σB}(x) w k)` is integrable for
`compactHaar N` times the product measure `μ^{dim}` on the radical coordinates of `σB`, then
`(k, y) ↦ Θ(u_B(y) k)` is integrable for `compactHaar N` times `μ^{dim}` on the radical
coordinates of `B`, and the two integrals over these product measures agree.

With `μG = Measure.haar`, right invariant by
`Langlands.Archimedean.isMulRightInvariant_archimedeanGL`, the parabolic formulas of
`ParabolicIwasawa.exists_lintegral_parabolic` (for `B`) and
`WeylParabolicIwasawa.lintegral_weyl_parabolic` (for `w⁻¹ P_{σB} w`) hold with the same
constant. `CoordinateIwasawaExchange.eq_map_coordinatePoint` turns them into two descriptions
of `μG` as an image measure, with the same factor `ι_B(m)`, and
`CoordinateIwasawaExchange.integral_exchange` with the weight `ε = 1` and the normalizing
function of `LeviNormalizer.exists_levi_normalizer` equates the two integrals.
