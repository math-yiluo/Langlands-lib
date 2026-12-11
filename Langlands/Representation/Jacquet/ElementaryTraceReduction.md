# Elementary traces through compression on a factorized level

The module `Langlands.Representation.Jacquet.ElementaryTraceReduction` proves
`Langlands.Jacquet.twistedDistribution_elementaryTest_of_level`. This theorem computes
the twisted trace of an elementary test function by its factorized level `J`. The
module also proves the lemmas for moving the resulting trace from level `J` to level
`K`. From these results, two modules prove the statements of
`Langlands.Representation.Jacquet.ElementaryTrace`:

- `Langlands.Representation.Jacquet.ElementaryTraceProof` proves
  `ElementaryTraceStatement`;
- `Langlands.Representation.Jacquet.TwistedElementaryTraceProof` proves
  `TwistedElementaryTraceStatement`.

## Notation

`G` is a locally compact, Hausdorff, totally disconnected topological group with
a Haar measure `μ`. `ρ` is an admissible complex representation of `G` on `V`.
`N`, `M` and `Nbar` are subgroups, with `N` and `M` closed and `M` normalizing
`N`. `t` is a central element of `M`. `K` and `J` are compact open levels with
`IsElementaryTraceLevel K J N M Nbar t σ`. Its fields give:

- `J ⊆ K` and `J ∩ M = K ∩ M`;
- `t` is an Iwahori contraction for `J` (`IsIwahoriContraction J N M Nbar t`);
- the `J`-support `elementarySupport J M t σ` is the double coset `J t J`;
- any `k ∈ K` with `k⁻¹ m t σ(k) = m' t` for `m, m' ∈ K ∩ M` lies in `J`.

`S_K = elementarySupport K M t σ` is the set of the `k⁻¹ m t σ(k)` with `k ∈ K`
and `m ∈ K ∩ M`. The test function `elementaryTest K M t σ μ hM hσ hopen` is
`μ(K)⁻¹ 1_{S_K}`. `A` is a `σ`-intertwiner `ρ ≃ ρ ∘ σ` with `A ^ l = 1` for
some `l > 0`, `A'` is its restriction to `V^J`, and `C` is the compression
`Jacquet.compressedAction ρ hρ J hJ t`, `v ↦ e_J(ρ(t) v)` on `V^J`.

## The main theorem

`twistedDistribution_elementaryTest_of_level` proves the following. Let `σ`
preserve `J`, `N`, `M` and `Nbar`, and be continuous. Then the
`K ∩ M`-fixed coinvariants `(V_N)^{K ∩ M}` are finite dimensional, and

`twistedDistribution μ ρ hρ A (elementaryTest K M t σ μ hM hσ hopen)
 = elementaryTraceDensity N M hN hMN t · trace (twistedElementaryJacquetAction ρ N M hMN J A … t)`.

The trace on the right is taken on `(V_N)^{J ∩ M}`. The theorem does not
assume that `σ` preserves `K`, nor that `σ` has finite order.

### Route

1. **Coset decomposition of the support.** The lemmas in the namespace
   `IsElementaryTraceLevel` describe `S_K` by `S_J`:
   - `exists_twistedConj`: every `x ∈ S_K` has some `k ∈ K` with
     `k⁻¹ x σ(k) ∈ S_J`;
   - `mem_of_twistedConj`: such an `x` lies in `S_K`;
   - `inv_mul_mem`: two such `k` lie in the same left coset of `J`, by the
     transporter field.

   `twistedConj_mem_elementarySupport` shows that `S_J` is stable under
   `y ↦ j⁻¹ y σ(j)` for `j ∈ J`. Together these give `indicator_eq_sum`:
   `1_{S_K}(x) = ∑_{q ∈ K/J} 1_{S_J}(k_q⁻¹ x σ(k_q))`, with `k_q = q.out`.
   `finite_quotient_compactOpenLevel` shows that `K/J` is finite.
2. **Test function.** With `S_J = J t J`, `elementaryTest_eq_sum` writes the
   test function as `μ(K)⁻¹ ∑_q L_{k_q} R_{σ(k_q)} 1_{J t J}`. Here
   `L_g f (x) = f(g⁻¹ x)` and `R_g f (x) = f(x g)`
   (`Hecke.TestFunction.leftTranslate`, `rightTranslate`).
3. **Translation invariance.** The published
   `BaseChange.twistedDistribution_twistedTranslate` (module
   `Langlands.BaseChange.RegularElementaryTraceReduction`) shows that each
   twisted translate has the twisted trace of `1_{J t J}`. Its modular
   hypothesis `renardModular (σ k) = 1` comes from
   `HarmonicAnalysis.Distribution.RenardModular.regularity`. That theorem is
   applied to the compact subgroup `σ(K)`, the image of `K` under the
   continuous `σ`. The twisted trace of the test function is therefore
   `μ(K)⁻¹ [K : J]` times that of `1_{J t J}`.
4. **Compression.** The published
   `BaseChange.twistedDistribution_doubleCosetIndicator` (module
   `Langlands.BaseChange.DoubleCosetTwistedTrace`) gives
   `μ(J) [J : J ∩ t J t⁻¹] · trace_{V^J}(A' C)`. `A` preserves `V^J` by
   `twist_mem_fixedVectors`.
5. **Scalars.** `Jacquet.relIndex_mul_measure` gives `[K : J] μ(J) = μ(K)`,
   and `μ(J)` is a nonzero finite number. `natCard_quotient_conjIntersectionSubgroup`
   gives `[J : J ∩ t J t⁻¹] = iwahoriIndex J N t`.
   `elementaryTraceDensity_eq_iwahoriIndex` identifies that index with the
   density. It uses `Jacquet.closedNormalizerCharacter_mul_iwahoriIndex`: the
   Haar modulus of `t` on `N` times the index is `1`.
6. **Trace on the Jacquet module.** `trace(A' C) = trace(C A')`
   (`LinearMap.trace_mul_comm`). The theorem
   `trace_compressedAction_mul_twist_of_iwahoriContraction` of the module
   `Langlands.Representation.Jacquet.TwistedIwahoriContractionTrace` gives
   `trace(C A') = trace Z`, with `Z` the twisted elementary Jacquet operator at
   level `J`. Its inputs are:
   - admissibility, for the finite dimension of `V^J`;
   - the centrality of `t` in `M`;
   - `A ^ l = 1`;
   - the compatibility `p (C (A' x)) = Z (p x)`. This follows from the published
     `Jacquet.mk_compressedAction_of_iwahoriContraction`, which says that the
     quotient map carries `C` to the action of `t`.

   Finite dimension of `(V_N)^{J ∩ M}` is the published
   `Jacquet.finiteDimensional_fixedVectors_action_of_iwahoriContraction`.
   `IsElementaryTraceLevel.comap_eq` transfers it to `(V_N)^{K ∩ M}`, the same
   submodule.

### From level `J` to level `K`

`twistedElementaryJacquetAction_eq_restrict` writes the twisted elementary
operator as the restriction of `action t ∘ coinvariantTwist A` to the fixed
space. `mapsTo_twistedElementaryJacquet` supplies the invariance needed for that
restriction. `trace_restrict_congr` says that restrictions of equal
endomorphisms to equal submodules have equal traces. From these:

- `trace_twistedElementaryJacquetAction_congr`: the trace depends on the level
  only through its intersection with `M`;
- `trace_twistedElementaryJacquetAction_one`: for `σ = 1` and an intertwiner
  acting as the identity, the descended twist is the identity. The trace is then
  that of `elementaryJacquetAction` at any level with the same intersection with
  `M`.

## Provenance

The statements are the Jacquet-module form of J.-P. Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*, Duke Math.
J. 61 (1990), §3. Proposition 4 (p. 522) expresses the trace of `π` on the
elementary function as `q^{2⟨τ, ρ_0⟩}` times the average of the character
`ch_π(mt)` over `m ∈ K_{t,F}`, for `t = ϖ^τ`. Labesse's proof integrates the
character against the Jacobian of `(g, m) ↦ g⁻¹ m g`. At `mt` with
`m ∈ K_{t,F}` this Jacobian is `q^{2⟨τ, ρ_t⟩}`. On p. 523 he
recalls Casselman's theorem `ch_π(mt) = ch_{π_N}(mt)` for `m ∈ K_{t,F}` and
states the twisted analogue on the generator component.

The Lean proof takes a different route. It does not integrate characters. It
decomposes the support into `J`-double cosets and compresses by `t` on the
`J`-fixed vectors. It passes to the Jacquet coinvariants through the
stable-image form of Jacquet's lemma, which follows David Renard,
*Représentations des groupes réductifs p-adiques*, VI.6.1. The density is the
inverse Haar modulus of `t` on `N`, which this module computes as the Iwahori
index.
