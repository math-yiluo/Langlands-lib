# Existence of the unitary globalization

Module: `Langlands.Representation.RealReductive.GlobalizationExistence`.

Setting. `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with
`K = R.maximalCompact` and Lie algebra `𝔤 = R.lieAlgebra`. `(ρ, π)` is an admissible
`(𝔤_ℂ, K)`-module on `V`. `b : InvariantPositiveForm ρ` is a positive definite `K`-invariant
Hermitian form with `b(π(1 ⊗ Y) x, y) + b(x, π(1 ⊗ Y) y) = 0` for `Y ∈ 𝔤`. The module proves
the existence half of `UnitaryGlobalizationStatement`. The unitary globalization is the
completion `H` of `(V, b)` with the operators `globalRep g` of
`Langlands.Representation.RealReductive.GlobalizationGroupLaw`.

## Main results

- `exists_isUnitaryGlobalization_of_denseRange` (a criterion, namespace
  `Langlands.RealReductive`). Let `H` be a unitary Hilbert representation of `G` and
  `j : V →ₗ[ℂ] H` injective with dense range. Suppose `j` carries `ρ(k)` to `H(k)`, carries `b`
  to the inner product, and `j (π(1 ⊗ X) u)` is a Lie derivative of `j u` along `X`
  (`HasLieDerivativeFrechet`) for every `X ∈ 𝔤`, `u ∈ V`. If `V` is admissible, `j` corestricts
  to a linear isomorphism `e` of `V` onto `harishChandraSpace R H.toFrechet`, and `(H, e)` is a
  unitary globalization (`IsUnitaryGlobalization`).
- Namespace `Langlands.RealReductive.UnitaryCompletion`, for a skew series `S` on the completion
  with `S.ι = embed` (`hι`), `S.op = lieOp R π` (`hop`) and bracket the commutator (`hbr`):
  - `globalHilbert b S hGK hι hop hbr : HilbertRepresentation G`. Its space is
    `FormCompletion.Completion b.toInnerProductCore` and its action is `globalHom`
    (`globalHilbert_action_apply`).
  - `inner_globalRep`, `globalHilbert_isUnitary`: the action is unitary.
  - `hasLieDerivativeFrechet_ι`: `S.ι (π(1 ⊗ X) u)` is the Lie derivative of `S.ι u` along `X`.
  - `globalRep_compact_ι`: `globalRep k (S.ι w) = S.ι (ρ k w)` for `k ∈ K`.
  - `exists_isUnitaryGlobalization_globalHilbert`: `globalHilbert` with the corestriction of
    `S.ι` is a unitary globalization of `(ρ, π, b)`.
  - `coe_lieBr`: the bracket `lieBr R` is the commutator of `𝔸`.
  - `exists_isUnitaryGlobalization`: a unitary globalization exists. It is
    `exists_isUnitaryGlobalization_globalHilbert` for `S = skewSeries b hGK hadm hb`.

## Proofs

- Criterion. Each `j u` is `K`-finite: the span of its orbit is the image under `j` of the
  finite-dimensional span of the orbit of `u`. `j(V)` consists of smooth vectors by
  `le_smoothVectorsFrechet`, since it is stable under the Lie derivatives
  `j u ↦ j (π(1 ⊗ X) u)`. Conversely, a `K`-finite vector of `H` is orbit-finite for the
  restriction of `H` to `K`. That restriction is jointly continuous
  (`continuous_action_maximalCompact`). So the vector lies in the range of `j` by
  `Langlands.Analysis.mem_range_of_isOrbitFinite` (with the Haar probability measure of `K`,
  the density of `j(V)` and the admissibility of `V`). Therefore the corestriction
  `V → harishChandraSpace R H.toFrechet` is bijective. The four conditions of
  `IsUnitaryGlobalization` are the hypotheses; the Lie derivative condition uses
  `HasLieDerivativeFrechet.lieDerivativeFrechet_eq`.
- `hasLieDerivativeFrechet_ι`: `globalRep (exp (tX)) = Ug (tX)` (`globalRep_exp`), and
  `t ↦ Ug (tX) (ι u)` has derivative `ι (π(1 ⊗ X) u)` at `0` (`hasDerivAt_Ug_smul`, with
  `Ug 0 = 1`). Its difference quotients are the ones in `HasLieDerivativeFrechet`.
- `globalRep_compact_ι` combines `globalRep_compact` and `FormCompletion.extendRep_embed`.
- `exists_isUnitaryGlobalization_globalHilbert` applies the criterion with `j = S.ι`. Here
  `S.ι` is injective (`FormCompletion.embed_injective`) and has dense range, the inner products
  come from `FormCompletion.inner_embed`, and the other hypotheses are the results above.
