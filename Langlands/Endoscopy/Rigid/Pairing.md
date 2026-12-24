# The pairing of `H¹_ab(u → W, Z → G)` with `π₀(Z(Ĝ̄)⁺)`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), §5.3: Proposition 5.3 and its proof (printed p. 597), Corollary 5.4 (p. 598).
The author's errata (`kaletha-errata-addenda-2024`, §3, SHA-256
`4ab0b4d4ab22871bf59c16fe16ba5698a5ef57165a5158098f024c3f065f08b7`) correct Corollary 5.4: the
pairing is on `H¹_ab(u → W, Z → G)`, not `H¹(u → W, Z → G)`, for its left kernel to be trivial
(this matters only for `F = ℝ`).

## The groups `Z(Ĝ̄)⁺`

For `[Z → G] ∈ 𝓡` with `Ḡ = G/Z`, the isogeny `G → Ḡ` dualizes to `Ĝ̄ → Ĝ`, and `Z(Ĝ̄)⁺` is the
preimage of `Z(Ĝ)^Γ` in `Z(Ĝ̄)`. In the proof of Proposition 5.3 its character module is
computed from a maximal torus `S`:

`X^*(Z(Ĝ̄)⁺) = X_*(S̄) / (I X_*(S) + X_*(S_sc)) = π₁(Ḡ)/I π₁(G)`,

and the characters killing the identity component are the torsion elements. The definitions
below take the module `π₁(Ḡ)/I π₁(G)` for every valid object `X`. `ReductiveObject.IsValid`
constrains `q : G → Ḡ` only on `K`-points, so this module is Kaletha's `X^*(Z(Ĝ̄)⁺)` when `q` is
the quotient `G → G/Z`. That holds in characteristic `0`, but not for every valid object in
characteristic `p` (see `Langlands.Endoscopy.Rigid.Abelianized`). A diagonalizable
complex group is determined by its character module, so the definitions use the group of complex
points `Hom(π₁(Ḡ)/I π₁(G), ℂˣ)`:

- `ReductiveDualPlus hX` is `Z(Ĝ̄)⁺`, the characters of `YbarPlusRed hX = π₁(Ḡ)/I π₁(G)`;
  `IsInIdentityComponent` says that `ṡ` lies in `Z(Ĝ̄)⁺°` (trivial on the torsion), so that
  `π₀(Z(Ĝ̄)⁺)` is the quotient by these elements.
- For a torus `S`, `TorusDualPlus X` is `[Ŝ̄]⁺`, the characters of `Ȳ_+ = X_*(S̄)/I X_*(S)`
  (`S_sc = 1`).

## The pairing

Composing the isomorphism `ι : Ȳ_{+,tor}(Z → G) → H¹_ab(u → W, Z → G)` of Theorem 4.11 with the
embedding `Ȳ_{+,tor} ⊆ (π₁(Ḡ)/I π₁(G))_tor = π₀(Z(Ĝ̄)⁺)^*` of Proposition 5.3 gives Kaletha's
pairing (Corollary 5.4). `reductivePairing ι X hX x ṡ = ṡ(ι⁻¹(x))` and, for tori,
`torusPairing ιT X hX x ṡ = ṡ(ι_T⁻¹(x))` are its values in `ℂˣ`: Kaletha's pairing takes values
in `ℚ/ℤ`, and these are their images under `r ↦ e^{2πi r}` (the values are roots of unity since
`ι⁻¹(x)` is torsion). The normalized transfer factor (5.1), and its variant (5.10) for the convention `Δ'`, use the
torus pairing in this form.
The statements are in `Langlands.Endoscopy.Rigid.PairingStatement`.
