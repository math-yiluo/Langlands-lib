# Transport of an admissible embedding to the tori of admissible choices

Module `Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingTransport`.

## Source and purpose

In the transfer factors of Langlands–Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §1.3 and §3.2, the element `s` of the endoscopic datum gives an element
`s_T` of the dual torus of a maximal torus `T` of `G`. It is defined through an admissible
embedding `T_H → T` of a maximal torus of the endoscopic group `H`. Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. 184 (2016), proof of Proposition 5.6, uses an arbitrary
admissible embedding `f : T'_H → S`, where the Library's admissible choices
(`QuasiSplitChoice`, `IsQuasiSplitChoice`, module
`Langlands.Endoscopy.TransferFactor.Relative`) carry their own embedding
`f_c : T_H → T`. This module shows that through a strongly regular point the two embeddings are
identified by isomorphisms of tori over `F`. It then shows that `f` and `f_c` give the same
`s_T`. These are derived lemmas; they are not numbered statements of the sources.

## Setting and notation

- Composition of morphisms is written `≫`, from left to right.
- `F` is a nonarchimedean local field and `K` a separable closure of `F`. `B` and `BC` denote base
  change along `algebraBaseMap F K` of group schemes and of commutative group schemes.
  `affinePointsTarget T i (R)` is the map on `R`-points induced by `i : T → G`, and
  `GaloisPoint.extend F K` sends an `F`-point to the corresponding `K`-point.
- `D`, `q`, `a₀`, `dsc`, `dG`, `dH`, `ℓ`, `pair`, `art`, `jH`, `s₀`, `sH` are the quasi-split
  transfer data, and `hd` is `Weil.IsQuasiSplitTransferData` (module
  `Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`). For an admissible choice `c`
  (`hc : IsQuasiSplitChoice … γH γG c`), write `f_c : T_H → T` for `c.embedding` between
  the maximal tori `c.inclusionH : T_H → H` and `c.inclusion : T → G`. The point
  `c.point ∈ T_H(F)` maps to `γ_H` under `c.inclusionH`. Put `c.image = f_c(c.point) ∈ T(F)`.
  By the invariant in `hc.deltaIIIOne`, some `k ∈ G_sc(K)` satisfies
  `π(k) γ_G π(k)⁻¹ = c.inclusion(c.image)` in `G(K)`, where `π : G_sc → G` is the cover map.
  Both `c.rootDatum` for `G` and `c.rootDatumH` for `H` are on `T_K`, the latter transported
  along `(f_c)_K`. The element `c.sT` of the dual of `T` satisfies
  `jH(c.sT ∘ cocharacterTransport dH e_H f_c) = s` for a conjugating isomorphism `e_H`.
- `IsAdmissibleEmbedding dG dH ℓ iS iH f` says that `f : T'_H → S` agrees with `ℓ` after
  conjugating isomorphisms of the pinned tori onto `T'_{H,K}` and `S_K`.
  `IsConjugatingIso dH iH h e` says that `e` from the pinned torus of `H` onto `T'_{H,K}` is
  `Int(h)` on `K`-points (module `Langlands.Endoscopy.TransferFactor.SplittingInvariant`).
  `cocharacterTransport dH e f` is `y ↦ y ≫ e ≫ f_K` on cocharacters. It and
  `IsAdmissibleEmbedding` are from the module `Langlands.Endoscopy.TransferFactor.EndoscopicGroup`.
  `CentralizerLeImage F K iS g` says that the centralizer of `g` in `G(K)` lies in the image of
  `S(K)` (module `Langlands.Endoscopy.TransferFactor.TransportSteps`).

## Statements

- `innerIso_one_hom G : (G.innerIso 1).hom = 𝟙 _`. Conjugation by the unit point is the
  identity.
- `exists_coroot_eq_of_isQuasiSplitChoice … hd hc P hP j`: for admissible choices `c` and any
  root datum `P` of the maximal torus `T_{H,K}` of `H_K`
  (`hP : IsRootDatumOf (B c.inclusionH) P`), every coroot `β^∨ = P.coroot j` is carried by
  `f_c` to a coroot `α^∨ = c.rootDatum.coroot a` of `(G_K, T_K)`: `β^∨ ≫ f_c = α^∨`. Moreover
  `⟨α, y ≫ f_c⟩ = ⟨β, y⟩` for every cocharacter `y` of `T_{H,K}`.
- `exists_torusIso_comp_eq_of_isAdmissibleEmbedding … hd hreg hc hiS hiH hf hδH hδS hcS hy`.
  The hypotheses are:
  - `γ_G` is strongly regular (`hreg`);
  - `iS : S → G` and `iH : T'_H → H` are maximal tori and `f : T'_H → S` is an admissible
    embedding;
  - `δ'_H ∈ T'_H(F)` maps to `γ_H` under `iH` and to `δ_S` under `f`;
  - the centralizer of `iS(δ_S)` in `G(K)` lies in `S(K)` (`hcS : CentralizerLeImage …`);
  - `y ∈ G(K)` satisfies `y · iS(δ_S) · y⁻¹ = c.inclusion(c.image)`.

  Then there are isomorphisms `φ : T ≅ S` and `ψ : T_H ≅ T'_H` over `F` with
  `f_c ≫ φ = ψ ≫ f`, `ψ ≫ iH = c.inclusionH`, `ψ(c.point) = δ'_H`, and
  `iS(φ(t)) = y⁻¹ · c.inclusion(t) · y` for every `t ∈ T(K)`.
- `exists_dualTorus_transport_of_isAdmissibleEmbedding`, under the same hypotheses: there are
  `φ : T ≅ S` and `ψ : T_H ≅ T'_H` as in the previous theorem (`f_c ≫ φ = ψ ≫ f` and
  `ψ ≫ iH = c.inclusionH`), a point `h ∈ H(K)` and an isomorphism `e'_H` of the pinned torus of
  `H` onto `T'_{H,K}` with `IsConjugatingIso dH iH h e'_H`. Moreover
  `jH(c.sT ∘ (φ⁻¹_K)_* ∘ cocharacterTransport dH e'_H f) = s` (`D.s`), where `(φ⁻¹_K)_*` is
  `x ↦ x ≫ φ⁻¹_K` on cocharacters of `S_K`, and `φ` satisfies the
  same `K`-point formula. So `c.sT ∘ (φ⁻¹)_*` is the element `s_T` of the dual of `S`, computed
  with the admissible embedding `f`.

## Proofs

`exists_coroot_eq_of_isQuasiSplitChoice`. A conjugating isomorphism onto `T_{H,K}` (from
`Weil.transported_coroots`, module `Langlands.Endoscopy.TransferFactor.WeilEndoscopicCentralizerProof`)
makes `c.inclusionH` a maximal torus (`conjugatingIsoMaximalTorus`). It identifies the roots of
`P` with those of the pinned root datum (`conjugatingIsoRoots`). The roots of
`c.rootDatumH` are characters of `T_K`. By `hc.rootsH` and the definition of `rootFinsetFrom`,
each such root `χ` pulls back to a root `(f_c)_K ≫ χ` of `B c.inclusionH` on `T_{H,K}`.
This pullback is injective on characters. A cardinality count
(`exists_eq_of_mem_range_of_card`) then matches the two root systems.
The coroot of `c.rootDatumH` matched with `β` is `β^∨ ≫ (f_c)_K`
(`Weil.transported_coroots`), so `root_eq_of_coroot` matches the roots. The field `rootSubpairing`
of `IsQuasiSplitChoice` gives the root `α` of `c.rootDatum` with `α^∨ = β^∨ ≫ f_c` and
`f_c ≫ α = β`.

`exists_torusIso_comp_eq_of_isAdmissibleEmbedding`. The centralizer of `γ_T = c.image` in
`G(K)` lies in `T(K)` (`Weil.choiceCentralizerLeTorus`), and that of `γ_H` in `H(K)` lies in
`T_H(K)` (`Weil.endoscopicCentralizerLeTorus`). The Library's `exists_torusIso_of_centralizer`
then gives `φ : T ≅ S` equal to `Int(y⁻¹)` on `K`-points. `exists_torusHIso_of_centralizer`
gives `ψ : T_H ≅ T'_H` with `ψ ≫ iH = c.inclusionH` and `ψ(c.point) = δ'_H` (both from the
module `Langlands.Endoscopy.TransferFactor.TorusTransportFields`). The identity
`f_c ≫ φ = ψ ≫ f` is checked over `K` with `comp_eq_comp_of_weyl` (module
`Langlands.Endoscopy.TransferFactor.TorusTransportWeyl`). It is applied on the `K`-tori of `c`
themselves:
- the base tori are `T_K` and `T_{H,K}` with the root datum `P` of `T_{H,K}` from
  `rootDatumExistence` and `c.rootDatum`;
- the coroot correspondence along `f_c` is `exists_coroot_eq_of_isQuasiSplitChoice`;
- the isomorphisms to `T_K` and `T_{H,K}` are identities (conjugation by `1`,
  `innerIso_one_hom`);
- the isomorphisms to `S_K` and `T'_{H,K}` are `e_c⁻¹ ≫ e_f` and `e_{H,c}⁻¹ ≫ e_{H,f}`, built from
  the conjugating isomorphisms of `c` and of `f`.

These satisfy the compatibility with `f_K` because `f_c` and `f` both induce `ℓ` on the pinned
tori (`IsSplitTorus.hom_ext_of_cocharacters_over_field`). The points are `t = γ_T` in `T(K)`,
whose centralizer in `G(K)` lies in `T(K)`, and `δ = c.point` in `T_H(K)`. They satisfy
`f_c(δ) = t` and `f(ψ(δ)) = φ(t)`, because `y` conjugates `δ_S` to `γ_T` and
`f(ψ(c.point)) = δ_S`. The equality over `K` descends to `F` because base change from `F` to `K` is faithful
(`GaloisCocharacterDescent.faithful_algebraPullback`).

`exists_dualTorus_transport_of_isAdmissibleEmbedding`. Take `φ`, `ψ` from the previous theorem
and `(h, e_H)` from the field `dualTorus_eq` of `IsQuasiSplitChoice`. These give a conjugating
isomorphism onto `T_{H,K}` with `jH(c.sT ∘ cocharacterTransport dH e_H f_c) = s` (with the
field `sT`). The isomorphism `e'_H = e_H ≫ ψ_K` is conjugating for `iH` because
`ψ ≫ iH = c.inclusionH`. Finally `ψ ≫ f ≫ φ⁻¹ = f_c` gives `(φ⁻¹)_* ∘ cocharacterTransport dH e'_H f =
cocharacterTransport dH e_H f_c`.
