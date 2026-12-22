# The centralizer of `γ_T` for admissible choices

Module `Langlands.Endoscopy.TransferFactor.ChoiceCentralizer`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§3.1 (the torus `T` is the centralizer of a strongly regular `γ`) and definition (3.4) of
`inv(γ_H, γ_G)` (p. 26).

## Statement

`ChoiceCentralizerLeTorusStatement` has the binders of `DeltaZeroIndependenceStatement`
(module `Langlands.Endoscopy.TransferFactor.RelativeStatements`) without the absolute value `v`.
Assume the fixed data satisfy `IsQuasiSplitTransferData`. Let `γ_G ∈ G(F)` be strongly regular
(`IsStronglyRegularPoint F K γG`), and let `c` be admissible choices for `(γ_H, γ_G)`
(`IsQuasiSplitChoice … γH γG c`). Then
`CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image` holds. That is,
every `g ∈ G(K)` commuting with `γ_T = i(c.image)` lies in `i(T(K))`, where `i = c.inclusion` is
the maximal torus `T` of the choices.

`CentralizerLeTorus` is the hypothesis of `DeltaIIIOneValueEqStatement` (module
`Langlands.Endoscopy.TransferFactor.InvariantUniqueness`). With this statement, that one applies
to the factor `deltaIIIOne` inside `deltaZero` for any admissible choices.

## Provenance

In LS, `T` is the centralizer of the strongly regular element `γ`, the image of `γ_H` under the
admissible embedding. In the Library's `QuasiSplitChoice`, `T` is any maximal torus of `G` over
`F` containing `γ_T`. `IsQuasiSplitChoice` requires a value of `Δ_III₁`, so it supplies
`h ∈ G_sc(K)` with `x γ_G x⁻¹ = γ_T` for `x` the image of `h` in `G(K)`, and with
`x σ(x)⁻¹ ∈ T(K)` for every `σ`. Strong regularity gives a maximal `F`-torus `T'` whose `K`-points
form the centralizer of `γ_G`. So the centralizer of `γ_T` is `x T'(K) x⁻¹`, which contains `T(K)`.

The standard argument that it equals `T(K)`:

1. Since `x σ(x)⁻¹ ∈ T(K)` and `T(K)` centralizes `x T'_K x⁻¹`, the subgroup `x T'_K x⁻¹` of
   `G_K` is stable under `Aut(K/F)`. It descends to a closed `F`-torus `T''` of `G`.
2. `T(K)` is dense in the reduced scheme `T_K` and lies in `T''(K)`, so `T → G` factors through
   `T''`.
3. Maximality of `T` (`IsMaximalTorus`) makes `T → T''` an isomorphism.

The statement records this derived fact. LS do not state it as a lemma.
