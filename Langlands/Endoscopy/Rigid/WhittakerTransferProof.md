# Relative transfer for (5.10) with pinned Weil data

Module `Langlands.Endoscopy.Rigid.WhittakerTransferProof`. It proves
`Langlands.Endoscopy.Rigid.RigidWhittakerWeilTransferStatement`
([WeilTransferStatement](WeilTransferStatement.md)) as the theorem
`Langlands.Endoscopy.Rigid.rigidWhittakerWeilTransfer`.

T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
§5.4, pp. 608–609, identifies (5.10) for the refined datum `(H, 𝓗, ṡ, η)` with
(5.1) for `(H, 𝓗, ṡ⁻¹, η)`. This allows the application of Proposition 5.6 in §5.3.
For the convention `Δ'` see R. Kottwitz and D. Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer* (2012), §§5.1 and 5.5.

## Statement proved

Fix the canonical extension and torus family of the statement, the pinned
refinement of `D` and the Weil transfer data with correspondence restricted
to tori. The hypothesis `IsWhittakerNormalizedPrime` says that `D'` is the
inverse datum and that `Δ` has Whittaker normalization with scalar `ε` for
`D'`. The statement takes `ε ≠ 0`, a rigid inner twist `(ψ, z) : G → G'`,
a cochain `u` realizing `ψ⁻¹` and two strongly matching pairs.
If `w₁`, `w₂` are values of (5.10) (`IsRigidFactorValue'`) for `ṡ` at
`(γ₁, δ'₁)`, `(γ₂, δ'₂)` and `r` is a value of the relative factor of `G'` for `D'`
(`IsInnerFormRelativeFactorValue D' …`), then `w₁ = w₂ · r`.

## Proof

The proof applies the following form of Kaletha's Proposition 5.6 for (5.1),
`Langlands.Endoscopy.Rigid.rigidFactorTransfer_of_isWhittakerNormalized`
([LanglandsShelstadTransferProof](LanglandsShelstadTransferProof.md)).
It gives the relative identity directly for a factor with Whittaker normalization.
We apply it to `D'`, the refined element `ṡ⁻¹`, the same `ε` and the same `Δ`.

1. From `IsPinnedRigidDatum.refined` we obtain the refinement of `D`.
   `IsRefinedEndoscopicDatum.of_isInverseDatum` gives the refinement of `D'`
   by `(H, 𝓗, ṡ⁻¹, η)`. The fields `dualGroup`, `dualTori`, `center` do not involve the endoscopic
   datum or `ṡ`. The field `endoscopic` only involves the group `𝓗`, and `D'.group = D.group`.
   The same projection `p` works for `image`, since `centerImage` and `pinnedCenter` are
   compositions with homomorphisms, so `pinnedCenter p (centerImage ṡ⁻¹)` is the inverse of
   `pinnedCenter p (centerImage ṡ)`. Its image under `jH` is `D.s⁻¹ = D'.s`.
2. `Weil.IsQuasiSplitTransferData.of_isInverseDatum` transfers the Weil data from
   `D` to `D'`. Only the field `dualH` involves the datum. Rewriting the group by
   `D'.group = D.group` preserves the pinned section and embeddings.
3. The Whittaker hypothesis `IsWhittakerNormalized D' … ε Δ` is the second half of
   `IsWhittakerNormalizedPrime`. The same scalar multiplies the quasi-split
   terms at both pairs. This step requires no choice of a reference pair.
4. At each pair write the witness of (5.10) as terms `(a, b)` with `w = a · b`.
   By `IsRigidFactorTerms.inv` ([SL2PairingInverse](SL2PairingInverse.md)),
   inverting the transported refinement gives terms `(a, b⁻¹)` for `ṡ⁻¹`.
   The correction in (5.1) now gives `a · (b⁻¹)⁻¹ = a · b`, so the same
   `w` is a value of (5.1) for `ṡ⁻¹`.
5. The relative factor value `r` for `D'` is the hypothesis `IsInnerFormRelativeFactorValue`
   of the applied theorem, which is stated for its datum, here `D'`.

The conclusion is `w₁ = w₂ · r`. The applied theorem uses the witnesses
of the values and of the relative factor directly. It needs neither
separate strong matching proofs nor a proof that `ε` is nonzero.
