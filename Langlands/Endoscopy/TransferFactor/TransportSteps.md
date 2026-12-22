# Steps of the transport step of Langlands–Shelstad Theorem 3.7.A

Lean module: `Langlands.Endoscopy.TransferFactor.TransportSteps`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Theorem 3.7.A (pp. 28–29 of the PDF) and Lemmas 3.2.B, 3.3.B, 3.4.A, the remark before
Lemma 3.5.A and §3.6 (literature id `langlands-shelstad-1987-definition-transfer-factors`).

## Context

`DeltaZeroTransportStatement` (module `Langlands.Endoscopy.TransferFactor.RelativeSteps`) is the
step of the proof of Theorem 3.7.A for quasi-split `G` in which the admissible embedding changes.
Given two admissible choices `c` and `c'` (`IsQuasiSplitChoice`) for a pair `(γ_H, γ_G)` with
strongly regular `γ_G`, it asks for remaining choices (`a`-data, χ-data, `s_T`, root data with
bases, the embedding `T̂ → Ĝ` and the root homomorphisms of the Γ-splittings) for the embedding
data of `c'` (the tori `T'`, `T'_H`, the admissible embedding `f' : T'_H → T'` and the point
`δ'_H`) that are admissible and give the same `Δ_0` as `c`.

LS argue as follows. The two admissible embeddings differ by `Int(x)` for some `x` in the
simply connected cover `G_sc(K)` of the derived group, and `Int(x)` restricts to an isomorphism
`T → T'` defined over `F` that carries `γ_T = f(δ_H)` to `γ_{T'} = f'(δ'_H)`. One transports
the remaining choices of `c` along this isomorphism. Then `Δ_I` is multiplied by `⟨x_T, s_T⟩⁻¹`
(Lemma 3.2.B) and `Δ_III₁` by `⟨x_T, s_T⟩` (Lemma 3.4.A), `Δ_II` does not change (Lemma 3.3.B),
`Δ_III₂` does not change by transport of structure (remark before Lemma 3.5.A), and `Δ_IV`
depends only on `(γ_H, γ_G)` (§3.6).

This file states that argument in three steps. It contains no proofs.

## Definitions

- `CentralizerLeImage F K i p`: the centralizer of `p ∈ G(F)` in `G(K)` lies in the image of
  `T(K)` under `i : T → G`. For a maximal torus `i` containing `p`, together with the reverse
  inclusion (which holds because `T` is commutative), this says that `p` is strongly regular
  with centralizer `T`.
- `IsChoiceTransport a₀ γ_G c c' h h' φ φ_sc ψ`: the elements `h, h' ∈ G_sc(K)` conjugate `γ_G`
  to `γ_T` and `γ_{T'}` (fields `conj` and `conj'`, the first condition of
  `IsInvariantCocycle`). The isomorphisms `φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc` and
  `ψ : T_H ≅ T'_H` are defined over `F`. Here `T_sc` and `T'_sc` are the preimages of `T` and
  `T'` in the cover of `a₀`, the `scTorus` of `choiceWithTorus a₀ …`. On `K`-points, `φ` is
  conjugation by the image of `x = h' h⁻¹` in `G(K)` (field `torus`), and `φ_sc` is conjugation
  by `x` in `G_sc(K)` (field `scTorus`). Moreover `φ ∘ f = f' ∘ ψ` (`embedding`),
  `i'_H ∘ ψ = i_H` (`inclusionH`) and `ψ(δ_H) = δ'_H` (`point`).

## Statements

- `EndoscopicCentralizerLeTorusStatement`. Assume data satisfying `IsQuasiSplitTransferData`,
  a strongly regular `γ_G` and an admissible choice `c` for `(γ_H, γ_G)`. Then
  `CentralizerLeImage F K c.inclusionH γ_H` holds: the centralizer of `γ_H` in `H(K)` lies in
  `T_H(K)`. This is the strong regularity of `γ_H` in `H`. It means that `γ_H` determines
  the torus: two admissible choices have the same image `i_H(T_H) = i'_H(T'_H)` in `H`. It
  holds because `γ_H` is strongly `G`-regular: the
  roots of `T_H` in `H` correspond under the admissible embedding to roots of `T` in `G`, so
  `γ_H` is regular in `H`. Moreover, an element of `W(H)` fixing `δ_H` gives an element of
  `W(G)` fixing `γ_T`, and that element is trivial.
- `DeltaZeroTorusTransportStatement`. Assume the same data, a strongly regular `γ_G` and two
  admissible choices `c`, `c'`. Assume the centralizers of `γ_T` and `γ_{T'}` in `G(K)` lie in
  `T(K)` and `T'(K)` (`CentralizerLeTorus`, the premise of `DeltaIIIOneValueEqStatement` in
  `Langlands.Endoscopy.TransferFactor.InvariantUniqueness`). Assume also that the centralizer
  of `γ_H` in `H(K)` lies in `T_H(K)` and in `T'_H(K)`. Then for all `h, h' ∈ G_sc(K)`
  conjugating `γ_G` to `γ_T` and `γ_{T'}` there are `φ`, `φ_sc`, `ψ` with `IsChoiceTransport`.
  This is the first sentence of the proof of LS Theorem 3.7.A. The map `ψ` is `i'_H⁻¹ ∘ i_H`,
  since both tori are the centralizer of `γ_H`. The maps `φ` and `φ_sc` are conjugation by `x`,
  which maps `T` onto `T'` because the centralizers are the tori. They are defined over `F`
  because `σ(x) = z'(σ)⁻¹ x z(σ)` with `z(σ) = h σ(h)⁻¹` in `T_sc(K)` and
  `z'(σ) = h' σ(h')⁻¹` in `T'_sc(K)`, and conjugation by a point of a torus is trivial on that
  torus. The compatibility `φ ∘ f = f' ∘ ψ`
  needs the Weyl group of `H` to map into that of `G`, together with the strong regularity of
  `γ_T`.
- `DeltaZeroAlongTransportStatement`. Assume the hypotheses of the previous statement, together
  with `φ`, `φ_sc`, `ψ` satisfying `IsChoiceTransport`. Then there are remaining choices for the
  embedding data of `c'` such that:
  - `c'` with these fields satisfies `IsQuasiSplitChoice`;
  - `deltaIIOf` and `deltaIVOf` take the same values as for `c` (LS Lemma 3.3.B and §3.6);
  - for all values `v₁` of `Δ_I` and `v₃` of `Δ_III₁` for `c` (`IsDeltaIValue`,
    `IsDeltaIIIOneValue`), there are values `v₁'`, `v₃'` for the new choices with
    `v₁' v₃' = v₁ v₃` (LS Lemmas 3.2.B and 3.4.A);
  - every value of `Δ_III₂` for `c` (`IsDeltaIIITwoValue`) is a value for the new choices (the
    remark before LS Lemma 3.5.A).

  The intended choices are those of `c` transported along `φ`. With `h_s` and `e` the
  conjugating data of a splitting cocycle `z` of `T_sc`, take `x h_s` and `e` followed by `φ_sc`
  as the conjugating data for `T'_sc`. The resulting splitting cocycle of `T'_sc` is
  `σ ↦ φ_sc(z(σ)) φ_sc(z_inv(σ))⁻¹ z'_inv(σ)`, where `z_inv` and `z'_inv` are the cocycles
  `σ ↦ h σ(h)⁻¹` and `σ ↦ h' σ(h')⁻¹` of `IsInvariantCocycle`. The correction factors of
  `Δ_I` and `Δ_III₁` then cancel, by the naturality of the Tate–Nakayama pairing under
  `φ_sc` and its multiplicativity in the class.

## Relation to the functions `deltaI`, `deltaIIIOne`, `deltaIIITwo`

`deltaZero` uses the functions `deltaI`, `deltaIIIOne` and `deltaIIITwo`, which pick one value
satisfying the corresponding predicate. `DeltaZeroAlongTransportStatement` speaks only about the
predicates. To derive `DeltaZeroTransportStatement` from it, one also needs the uniqueness of
the three values for admissible choices. The Library states this uniqueness for `Δ_III₁` as
`DeltaIIIOneValueEqStatement`, under the premise `CentralizerLeTorus`.
