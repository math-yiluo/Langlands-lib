# Pinned Weil sections on the pinned dual groups of admissible choices (proof)

Module `Langlands.Endoscopy.TransferFactor.WeilChoiceSplittingRealizationFromPinnedProof`. It
proves `Weil.ChoiceSplittingRealizationFromPinnedStatement` (module
`TransferFactor.WeilChoiceSplittingRealizationFromPinned`) as the theorem
`Weil.choiceSplittingRealizationFromPinned`.

## `exists_weyl_conj_of_isChiEmbedding`

Namespace `Langlands.Endoscopy.TransferFactor`. Let `c` be the matrix part of a χ-data embedding
(`IsChiEmbedding grp P b ρX ρY q χ j x s c`). Then for every `w` there is a Weyl element `ω`
with

```
s w * j t * (s w)⁻¹ = j (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative))
```

for all `t`. *Proof.* `IsChiEmbedding` gives, at `w`, a Weyl element `ω` and a dual Tits element
`m` of `ω` with `m (s(w) j(t) s(w)⁻¹) m⁻¹ = j(t ∘ ρY(q w)⁻¹)` (`IsGaloisWeylTwist`).
`Cover.CanonicalEmbedding.isDualTitsElement_conj_torus` says that `m` acts on `j(T̂)` as `ω`.
Applied to `weylDual P ω⁻¹ (t ∘ ρY(q w)⁻¹)`, it gives `m j(…) m⁻¹ = j(t ∘ ρY(q w)⁻¹)`, by
`weylDual_mul` and `weylDual_one`. Cancelling `m` on both sides gives the claim. No uniqueness
or braid relation of Tits elements is used.

## `Weil.choiceSplittingRealizationFromPinned`

The proof introduces the two hypotheses and the data of
`Weil.RegularChoiceSplittingRealizationStatement`. Then:

1. The field `deltaIIITwo` of `IsQuasiSplitChoice` gives the matrix Γ-splittings `hsG`, `hsH`
   (`IsDualSplitting`) and the χ-data embeddings `hχG`, `hχH` of the choice.
2. `DeltaIIITwoChoicePinnedStatement` gives pinned dual groups `Gc` (in `L.toMatrixLGroup`) and
   `Hc` (in `⟨L.n, D.group, hH⟩`). Their torus embeddings are `c.dualTorus`, and their simple
   root embeddings are `c.rootHom` and `c.rootHomH`. The connectedness proof `hH` supplied by the
   statement serves for every `hH` of the conclusion, because proofs of a proposition are equal.
3. The fields `dualG` and `dualH` of `Weil.IsQuasiSplitTransferData` give pinned Weil sections
   `s₀` and `sH` of the fixed pinned dual groups. Only their field `locallyConstant` is used.
4. The fields of `Cover.IsPinnedWeilSection` for `s₀` on `Gc` are then:
   * `mem` and `map_mul`: `hsG.section_mem` and `hsG.section_mul`;
   * `locallyConstant`: from step 3;
   * `pinned`: `Cover.PinnedDualGroup.PinnedConjugationStatement` applied to `g = s₀ w`. Its
     torus hypothesis is `exists_weyl_conj_of_isChiEmbedding hχG w`, rewritten with
     `Gc.torusEmbedding = c.dualTorus`. Its root hypothesis is `hsG.section_root w`, rewritten
     with `Gc.rootEmbedding i = c.rootHom i` at `i` and at `i'`.

   The fields for `sH` on `Hc` follow in the same way from `hsH` and `hχH`.

The torus action `torusAction F K T` of `Cover.PinnedDualGroup.PinnedConjugationStatement` is
by definition `cocharacterLattice.galoisRepresentation F K T`. This is the `ρY` of the χ-data
embeddings of admissible choices, so the two statements match without conversion.
