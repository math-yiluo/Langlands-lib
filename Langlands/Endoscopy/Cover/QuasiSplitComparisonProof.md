# Proof of the comparison of the data over a separable closure and over a finite splitting field

Module `Langlands.Endoscopy.Cover.QuasiSplitComparisonProof`. The theorem
`Langlands.Endoscopy.Cover.quasiSplitCoverComparison` proves
`Langlands.Endoscopy.Cover.QuasiSplitCoverComparisonStatement` (see
[the statement](QuasiSplitComparison.md)). The χ-data embeddings are those of Langlands–Shelstad,
*On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6, and the cocycle and values
of `Δ_III₂` those of §3.5, as formalized in `Langlands.Endoscopy.TransferFactor`.

The statement concerns an admissible quasi-split choice `c` (`IsQuasiSplitChoice`) over a
separable closure `K` of `F`, a map `q : W →* Gal(K/F)` with dense range, and a finite Galois
extension `E ⊆ K` splitting the torus `c.torus`, with `q_E = finiteWeilMap q`, an
`IsArtinRestriction` reciprocity map `art_E`, the extension of characters `eX`, an isomorphism
`eY` of cocharacter lattices, and root pairings `P`, `PH` over `E` transported to
`c.rootDatum`, `c.rootDatumH` by `(eX, eY)` with bases of the same support. It asserts four
equivalences: for the χ-data embeddings on the `G` side and on the `H` side, for the
`Δ_III₂` cocycles (matched by `dualTransport eY`), and for the values of `Δ_III₂`. Over `E` the
χ-data are `χ_E = weilChi q_E art_E (chiRestriction c.chi)`; over `K` they are `c.weilChi`.

## The obstacle and how it is met

The transport theorems `chiEmbeddingTransport` (module
`Langlands.Endoscopy.Cover.ChiEmbeddingTransportProof`) and `deltaIIITwoCocycleTransport` (module
`Langlands.Endoscopy.Cover.DeltaIIITwoCocycleTransportProof`) require the χ-data on the second
side to agree with the transported χ-data on `W_{+α}` for **every** character `α`, while the
field `chi_weilChi` of `IsQuasiSplitChoice` relates `c.weilChi` to `c.chi` only at the roots of
`G`. The proof therefore goes through an intermediate family over `K`,

`χ_K(α, w) = χ_E(eX⁻¹ α, w)`,

for which the transport hypothesis holds by definition (`hχT`), and then replaces `χ_K` by
`c.weilChi` using that the conditions only involve roots and their Galois images.

## Auxiliary results in `Langlands.Endoscopy.TransferFactor`

- `IsWeilChiDatum.of_eqOn`: if `χ` and `χ'` agree on `W_{+α}` for every `α` in a set `R'`
  containing `R`, `-R` and the images of `R` under `W`, then the four conditions of
  `IsWeilChiDatum` on `R` for `χ` give those for `χ'`. Each condition evaluates `χ` only at
  `(α, v)`, `(-α, v)`, `(σ_w α, w v w⁻¹)` or `(α, v²)` with `α ∈ R`, `v ∈ W_{+α}`, and the
  arguments stay in the right stabilizers (`neg_mem_plusStabilizer`, `conj_mem_plusStabilizer`,
  `mul_self_mem_plusStabilizer` of `Langlands.Endoscopy.Cover`).
- `orbitCochain_eq_of_eqOn`, `chiCochain_eq_of_eqOn`: the cochains of LS (2.5) depend on
  `χ α` only through its values on `W_{+α}`, `α ∈ R`, because with the representatives of
  `IsChiChoice` every value of `χ` that enters is taken at an element of `W_{+α}`
  (`cosetCocycle_mem`, `plusStabilizer_le_pmStabilizer`).
- `isChiEmbedding_iff_of_eqOn`: if every image `σ_w α` of a root `α` of `P` lies in `R'`, and
  `χ`, `χ'` agree on `W_{+α}` for `α ∈ R'`, then `IsChiEmbedding … χ … c` holds if and only if
  `IsChiEmbedding … χ' … c` does; `R'` contains the roots and their negatives since the roots
  are their own images under `w = 1` and `-α` is a root (`RootPairing.neg_root_mem`).
- `isDeltaIIITwoCocycle_iff_of_eqOn`: the same for `IsDeltaIIITwoCocycle`, when `R'` contains the
  Galois images of the roots of both `P` and `PH`; the definition is unfolded and the previous
  result rewritten on the `G` side and on the `H` side.

Two membership facts for `pairingRootFinset` are private to the module.

## Auxiliary results in `Langlands.Endoscopy.Cover.IsPairingTransport`

For `h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY`:

- `isGaloisRootPairing`: if `q` is surjective, `IsGaloisRootPairing ρX' ρY' P'` gives
  `IsGaloisRootPairing ρX ρY P`: write `σ = q w` and move the pairing and the roots and
  coroots through `eX`, `eY` with the fields of `h`.
- `isRootSubpairing`: for a second transport `hH` of `PH` to `PH'` along the same `eX`, `eY`,
  `IsRootSubpairing P' PH'` gives `IsRootSubpairing P PH`.
- `isDualCocycle_dualTransport`: `dualTransport eY` carries the 1-cocycles `IsDualCocycle q ρY`
  to `IsDualCocycle q' ρY'` (by `IsPairingTransport.dualTransport_galois`).
- `isTorusPairing`: if `pair` satisfies `IsTorusPairing q' ρY'`, then
  `c ↦ pair (dualTransport eY ∘ c)` satisfies `IsTorusPairing q ρY`; multiplicativity on
  cocycles uses `isDualCocycle_dualTransport`, and coboundaries go to coboundaries by
  `dualTransport_galois`.

## Proof of `quasiSplitCoverComparison`

After `q_E = finiteWeilMap q` is substituted (`dsimp only; rw [hqE]`):

1. **Facts over `K`.** From `hc.deltaIIITwo` (whose first conjunct is discarded) come
   `IsGaloisRootPairing` for `c.rootDatum` and for `c.rootDatumH` and `IsTorusPairing` for
   `pair c.torus`; `hc.rootSubpairing` gives `IsRootSubpairing c.rootDatum c.rootDatumH`;
   `hc.rootDatum` gives `Set.range c.rootDatum.root = rootSet K c.inclusion`. Hence the root set
   is finite, every root of `c.rootDatum` lies in `R' = rootFinset K c.inclusion`
   (`mem_rootFinset`), and so does every Galois image `σ_{q w} α` of a root `α` of
   `c.rootDatum` or of `c.rootDatumH` (`hRG`, `hRH`; for `H`, a Galois image of a root of
   `c.rootDatumH` is a root of `c.rootDatumH`, which is a root of `c.rootDatum`).
2. **Agreement at the roots** (`hagree`). For `α ∈ R'` and `v ∈ W_{+α}` (for `q`),
   `χ_K(α, v) = c.weilChi(α, v)`: the stabilizer of `eX⁻¹ α` for `finiteWeilMap q` is that of
   `α` for `q` (`IsPairingTransport.plusStabilizer_eq`), `characterExtension (eX⁻¹ α) = α`
   since `eX = characterExtension`, and then `hc.chi_weilChi` and `hart` (on the stabilizer
   of a root, `art_E` followed by `E^× → K^×` is `art`, `IsArtinRestriction`) give the equality
   after unfolding `weilChi` and `chiRestriction`.
3. **Transport.** `chiEmbeddingTransport` applied to `P`/`c.rootDatum` and to
   `PH`/`c.rootDatumH` with the χ-data `χ_E` and `χ_K` (hypothesis `hχT`) and
   `j_E = c.dualTorus ∘ dualTransport eY` gives the equivalences of χ-data embeddings over `E`
   for `χ_E` with those over `K` for `χ_K`; `deltaIIITwoCocycleTransport` gives the same for the
   cocycles, with `a` matched to `dualTransport eY ∘ a`.
4. **First three conclusions.** Composing with `isChiEmbedding_iff_of_eqOn` and
   `isDeltaIIITwoCocycle_iff_of_eqOn` for `R'` (using `hRG`, `hRH`, `hagree`) replaces `χ_K` by
   `c.weilChi`; this gives the `G`-side, `H`-side and cocycle equivalences (`hcoc`).
5. **Values of `Δ_III₂`.** `finiteWeilMap q` is surjective by `finiteWeilMap_surjective`, since
   `q` has dense range. `IsDeltaIIITwoValue` is unfolded. From `K` to `E`: the conditions on
   the root pairings and the torus pairing over `E` come from those over `K` through
   `isGaloisRootPairing`, `isRootSubpairing` and `isTorusPairing` applied to the transports
   `hP`, `hPH`; a cocycle `a` over `K` giving the value is matched with
   `dualTransport eY⁻¹ ∘ a` over `E`, which is a cocycle by `hcoc` and gives the same value,
   because `dualTransport eY ∘ dualTransport eY⁻¹ = id` (`dualTransport_dualTransport_symm`).
   From `E` to `K`: the conditions over `K` are those of `hc.deltaIIITwo`, and a cocycle `a`
   over `E` is matched with `dualTransport eY ∘ a` by `hcoc`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
