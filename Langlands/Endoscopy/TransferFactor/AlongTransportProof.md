# Langlands–Shelstad Theorem 3.7.A, transport step, Weil-type group: choices along `φ`

Module `Langlands.Endoscopy.TransferFactor.AlongTransportProof`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), proof of Theorem 3.7.A (pp. 28–29), with Lemmas 3.2.B (p. 22), 3.3.B (p. 24), 3.4.A
(p. 26), the remark before Lemma 3.5.A (p. 27) and §3.6 (p. 28).

The theorem `Langlands.Endoscopy.TransferFactor.Weil.deltaZeroAlongTransportReduction` proves
`Weil.DeltaZeroAlongTransportReductionStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements`):

`Weil.DeltaIDeltaIIIOneTransportStatement → Weil.DeltaIIITwoChoiceCocycleClassStatement →
  Weil.DeltaZeroAlongTransportStatement`.

## The transported choices

Fix data satisfying `Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`, admissible choices
`c`, `c'` with the centralizer conditions, `h, h' ∈ G_sc(K)` and `φ : T ≅ T'`, `φ_sc`,
`ψ : T_H ≅ T'_H` satisfying `IsChoiceTransport`. Write `ΦX = splitCharactersCongr K φ`
(`χ ↦ χ ∘ φ_K⁻¹` on `X^*(T_K)`) and `ΦY = splitCocharactersCongr K φ` (`ν ↦ φ_K ∘ ν` on
`X_*(T_K)`); both commute with `Aut(K/F)`. The roots of `T` and of `T'` correspond under `ΦX`
(`IsChoiceTransport.mem_rootFinset`, from `IsChoiceTransport.baseChange_inclusion`: the field
`torus` of `IsChoiceTransport` gives `Int(x) ∘ i_K = i'_K ∘ φ_K` with `x` the image of `h' h⁻¹`,
by density of `K`-points), and so do the roots from `H` (`IsChoiceTransport.mem_rootFinsetFrom`)
and the roots of `T_H` under `ψ` (`IsChoiceTransport.mem_rootFinsetH`). Bijections `eR`, `eRH`
between the root index sets are obtained from these.

The new fields on the embedding data of `c'` are all those of `c` carried along `φ`, as in LS:

- `a`-data `α' ↦ a_{ΦX⁻¹ α'}`, χ-data `α' ↦ χ_{ΦX⁻¹ α'}`, and likewise the Weil-group χ-data;
- `s_T ∘ φ_K⁻¹ = c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative`;
- the root data `pairingTransport c.rootDatum eR ΦX ΦY` and
  `pairingTransport c.rootDatumH eRH ΦX ΦY`, with the transported bases (`baseTransport`);
- the embedding `dualEmbeddingTransport ΦY c.dualTorus` of `T̂'`, which has the image of
  `c.dualTorus`, and the root homomorphisms of `c` reindexed by `eR⁻¹`, `eRH⁻¹`.

Admissibility of the new choices (`IsQuasiSplitChoice`): the embedding data are those of `c'`. The
`a`-data and χ-data conditions follow from `IsADatum.congr` and `IsChiDatum.congr`, the Weil-group
χ-data condition from `plusStabilizer_transport`. The root datum condition is
`IsRootDatumOf.pairingTransport`: a root datum of `i : T → G` carried along `φ` is one of `i'`,
through `IsRootDatumOf.torusTransport` applied to `Int(x)` and `IsChoiceTransport.baseChange_inclusion`.
The subpairing and the roots from `H` follow from `IsRootSubpairing.transport` and
`range_pairingTransport_root`. The condition on the dual torus embedding uses the conjugating
isomorphism of `c` composed with `ψ_K` (`IsChoiceTransport.isConjugatingIso`,
`IsChoiceTransport.dualTorus_comp`); the condition that the new embedding maps the new `s_T` to
the element `D.s` of the endoscopic datum holds because `dualEmbeddingTransport ΦY c.dualTorus` evaluated at `s_T ∘ φ_K⁻¹` is
`c.dualTorus s_T`. The existence of values of `Δ_I`, `Δ_III₁` and `Δ_III₂` for the new choices
is given below.

## The five factors

- **`Δ_II` (LS Lemma 3.3.B).** `IsChoiceTransport.deltaIIOf_eq`: `Δ_II` of the new choices equals
  `Δ_II` of `c`. By `IsChoiceTransport.pointValues_image`, the character values of `γ_{T'}` at
  `ΦX α` are those of `γ_T` at `α` (`φ` carries `γ_T` to `γ_{T'}`); then `deltaII_congr`
  (module `Langlands.Endoscopy.TransferFactor.ToralTransport`) reindexes the product along `ΦX`.
  As in LS, `Δ_II` is unchanged.
- **`Δ_IV` (LS §3.6).** `IsChoiceTransport.deltaIVOf_eq`: the Weyl discriminant of `γ_T` for the
  roots of `T` in `G` and that of the point `δ_H` of `T_H` for the roots of `T_H` in `H` are
  reindexed along `ΦX` and `ΨX = splitCharactersCongr K ψ` (`weylDiscriminant_congr`, with
  `IsChoiceTransport.pointValues_image` and `IsChoiceTransport.pointValues_point`). As in LS, `Δ_IV` depends only on `(γ_H, γ_G)`.
- **`Δ_I` and `Δ_III₁` (LS Lemmas 3.2.B and 3.4.A).** These are not computed here: the hypothesis
  `Weil.DeltaIDeltaIIIOneTransportStatement` gives, for values `v₁`, `v₃` of `Δ_I`, `Δ_III₁` for
  `c`, values `v₁'`, `v₃'` for the new `a`-data and `s_T` with `v₁' v₃' = v₁ v₃`. In LS, `Δ_I` is
  multiplied by `⟨g_T, s_T⟩⁻¹` (Lemma 3.2.B) and `Δ_III₁` by `⟨g_T, s_T⟩` (Lemma 3.4.A), so only
  the product is unchanged; the hypothesis records exactly this. It also supplies the existence of
  `Δ_I` and `Δ_III₁` values required by admissibility.
- **`Δ_III₂` (remark before LS Lemma 3.5.A, transport of structure).** Every value `w` of `Δ_III₂`
  for `c` is a value for the new choices, by `IsDeltaIIITwoValue.transport` (module
  `Langlands.Endoscopy.TransferFactor.DeltaIIITwoTransport`). Its hypotheses are met as follows.
  The pairing `pair T'` satisfies `IsTorusPairing` by the field `correspondence.pairing` of
  `Weil.IsQuasiSplitTransferData` at the torus `T'`. Every function `a` of LS §3.5 for `c` is a
  1-cocycle: this is the first part of `Weil.DeltaIIITwoChoiceCocycleClassStatement`. For a
  1-cocycle `a`, `IsChoiceTransport.pair_eq` shows
  `pair T' (dualCongr ΦY ∘ a) γ_{T'} = pair T a γ_T`: `IsDualCocycle.transport` makes
  `dualCongr ΦY ∘ a` a 1-cocycle in `T̂'`, the field `correspondence.natural` applied to
  `φ : T → T'` (both tori) compares the two pairings, `dualCongr_comp_cocharacterMap` identifies
  the pulled-back cocycle with `a`, and `IsChoiceTransport.image_eq` identifies `φ(γ_T)` with
  `γ_{T'}`. This differs from LS, who note directly that `Δ_III₂` is defined by transport of
  structure; in the Library the pairings of different tori are related only through
  `correspondence.natural`, which applies to 1-cocycles.

These four items are the conjuncts of the conclusion of `Weil.DeltaZeroAlongTransportStatement`.

## Lattice and cocycle lemmas

- `cocharacterMap_hom_apply`, `dualCongr_splitCocharactersCongr`, `dualCongr_comp_cocharacterMap`:
  `cocharacterMap F K φ.hom` is `ΦY`, and `dualCongr ΦY t = t ∘ φ_K⁻¹`, whose pull-back along
  `φ_K` is `t`.
- `dualAct_dualCongr`, `IsDualCocycle.transport`: `dualCongr eY` commutes with the actions of `W`
  on dual tori when `eY` commutes with `Aut(K/F)`, so it carries 1-cocycles to 1-cocycles.
- `IsChoiceTransport.pointImage_point`, `pointImage_image`, `image_eq`, `pointValues_point`:
  `ψ` carries the point `δ_H` of `c` to that of `c'`, and `φ` carries `γ_T` to `γ_{T'}`, with the
  corresponding character values.
