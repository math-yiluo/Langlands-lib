# Pinned Weil sections on the pinned dual groups of admissible choices (statement)

Module `Langlands.Endoscopy.TransferFactor.WeilChoiceSplittingRealizationFromPinned`, namespace
`Langlands.Endoscopy.TransferFactor.Weil`. It contains one Prop-valued definition and does not
prove it:

```
Weil.ChoiceSplittingRealizationFromPinnedStatement : Prop :=
  Cover.PinnedDualGroup.PinnedConjugationStatement.{u, u, u} →
    DeltaIIITwoChoicePinnedStatement.{u} →
    RegularChoiceSplittingRealizationStatement.{u}
```

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6. There a Γ-splitting of `Ĝ` is a splitting `(B, T, {X_α})`, i.e. a pinning of the
complex reductive group `Ĝ`, that the action of the Weil group preserves. The statement is a
derived reduction in the Library's matrix model.

## The statements involved

* `Cover.PinnedDualGroup.PinnedConjugationStatement` (module `Cover.PinnedDualGroupConjugation`):
  let `(g, w) ∈ L.group`. Suppose conjugation by `g` acts on the torus `j(T̂)` of a pinned dual
  group as the Galois action of `w` followed by a Weyl element, and permutes its simple root
  homomorphisms. Then conjugation by `g` is the matrix form of a pinned automorphism. This is the
  field `pinned` of `Cover.IsPinnedWeilSection` at `w`.
* `DeltaIIITwoChoicePinnedStatement` (module `TransferFactor.WeilCoherencePinned`): at admissible
  choices `c` with `γ_G` strongly regular, the Γ-splitting `(c.base, c.dualTorus, c.rootHom)` is
  the splitting of a pinned dual group `Ĝ_c` of `(c.rootDatum, c.base)` realized in `L`. Likewise
  `(c.baseH, c.dualTorus, c.rootHomH)` is the splitting of a pinned dual group `Ĥ_c` realized in
  `D.group`.
* `RegularChoiceSplittingRealizationStatement` (module
  `TransferFactor.WeilSplittingTransportRealization`): the same pinned dual groups exist, and in
  addition `s₀` and `sH` are pinned Weil sections for them (`Cover.IsPinnedWeilSection`).

## Why the reduction holds

Take the groups `Ĝ_c` and `Ĥ_c` of `DeltaIIITwoChoicePinnedStatement`. It remains to check the
four fields of `Cover.IsPinnedWeilSection` for `s₀` on `Ĝ_c`, and for `sH` on `Ĥ_c`:

* `mem` and `map_mul`: the matrix Γ-splittings of `c` (`IsDualSplitting`, inside the field
  `deltaIIITwo` of `IsQuasiSplitChoice`) contain `section_mem` and `section_mul`;
* `locallyConstant`: the field `dualG` (resp. `dualH`) of `Weil.IsQuasiSplitTransferData` makes
  `s₀` (resp. `sH`) a pinned Weil section of the fixed pinned dual group, so it is locally
  constant;
* `pinned`: by `PinnedConjugationStatement`, which needs two hypotheses at each `w`. The simple
  root homomorphisms are permuted by `section_root` of `IsDualSplitting`. The action on the torus
  comes from the χ-data embedding of `c` (`IsChiEmbedding`). For each `w` it has a Tits
  representative `m` of a Weyl element `ω` with
  `m (s₀(w) j(t) s₀(w)⁻¹) m⁻¹ = j(t ∘ ρ(q w)⁻¹)` (`IsGaloisWeylTwist`). Since `m` acts on `j(T̂)`
  as `ω`, `s₀(w) j(t) s₀(w)⁻¹ = j(ω⁻¹ · (t ∘ ρ(q w)⁻¹))`.
