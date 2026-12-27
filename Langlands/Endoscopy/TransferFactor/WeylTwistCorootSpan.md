# Weyl elements and Galois twists on cocharacters divisible on the roots

Module `Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan`.

## Source and purpose

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §3.4, and
Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6, compare the element `s_T` of the dual of a maximal torus `T_H` of the endoscopic
group along different admissible embeddings and conjugating isomorphisms. Two such
identifications of `X_*(T_H)` with the cocharacter lattice of the pinned torus differ by a Weyl
element, and a Weyl element moves a cocharacter by an element of the coroot span. A point `t` of
the dual torus of `H` with `jH t = s` is trivial on the coroot span, because `s` is central in
`Ĥ` (the Library's `apply_corootSpan_eq_one`, module
`Langlands.Endoscopy.TransferFactor.SplittingChangeReduction`). This module proves the refined, divisible version of that fact that
is used when the comparison is applied to `x` with `k x` known, and the version for the Galois
twist `σ(φ) - φ` of a comparison map `φ`. These are derived lemmas; they are not numbered
statements of the sources.

## Setting and notation

- `RootPairing.Aut P`, `P.weylGroup`, `coweightEquiv`, `corootSpan` are Mathlib's automorphisms
  of a root pairing `P`, its Weyl group, the action on coweights and the `ℤ`-span of the coroots.
- `F` is a field, `K` an `F`-algebra field; base change along `algebraBaseMap F K` is written
  `B` (group schemes) and `BC` (commutative group schemes). `basePoints F K G` identifies
  `F`-morphisms `Spec K → G` with `K`-points of `B G`; `affinePointsTarget T i (K)` is the map on
  `K`-points induced by `i : T → G`.
- `GaloisPinningData F K H` is a pinning of `H_K` with split maximal torus
  `dH.toSplitPinning.torus`, inclusion `dH.toSplitPinning.inclusion` and root datum
  `dH.toSplitPinning.rootDatum`. `IsConjugatingIso dH iH h e` (module
  `Langlands.Endoscopy.TransferFactor.SplittingInvariant`) says that `e` from the pinned torus
  onto `T_{H,K}` is conjugation by `h ∈ H(K)` on points. `Splitting.embed dH x` is the image in
  `H(K)` of a rational point `x` of the pinned torus, and `Splitting.eval T ν c` the value at
  `c ∈ Kˣ` of a cocharacter `ν`.
- `cocharacterLattice.galoisRepresentation F K T σ` is the Galois action of `σ ∈ Gal(K/F)` on
  `X_*(T_K)`.
- In section `Choice`, the variables are those of the Library's
  `IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c` (module
  `Langlands.Endoscopy.TransferFactor.Relative`): `c` carries the torus `c.torusH ⊂ H`, its
  inclusion `c.inclusionH`, the admissible embedding `c.embedding` into the torus of `G`, and the
  character `c.sT` of `X_*` of that torus. The hypothesis `Weil.IsQuasiSplitTransferData`
  supplies the splitting for `H` through its field `dualH`.
  The map `cocharacterTransport dH eH f` sends a cocharacter `y` of the pinned
  torus of `H` to `y ≫ eH.hom ≫ f_K`, where `f_K` is the base change of `f` to `K`.

## Contents

### Namespace `Langlands.GroupScheme.AlgebraicFundamentalGroup`

- `coweightEquiv_sub_eq_smul_of_dvd P hw k y hy`. For an integral root pairing `P`, a Weyl
  element `w ∈ P.weylGroup` and a coweight `y` with `k ∣ ⟨α_i, y⟩` for every root `α_i`: again
  `k ∣ ⟨α_i, w y⟩` for all `i`, and `w y - y = k d` with `d ∈ corootSpan`. Proof by induction on
  the Weyl group (`RootPairing.weylGroup.induction`): for the reflection `s_j`,
  `s_j y - y = -⟨α_j, y⟩ α_j^∨ = k (-(c α_j^∨))` where `⟨α_j, y⟩ = k c`; the identity is trivial;
  for a product the two differences add.
- `IsNormalizingPoint.exists_sub_eq_smul_of_dvd hH hT hi hP hn k ξ hξ`. Let `i : T → H` be a split
  maximal torus of a connected reductive group over a field, with root datum `P`, and let the
  point `n` normalize `T` through the automorphism `σ` of `T` (`IsNormalizingPoint i n σ`). If
  `k ∣ ⟨α_j, ξ⟩` for every root, then `(ξ ≫ σ.hom) - ξ = k d` with `d ∈ corootSpan`.
  The lemma `IsNormalizingPoint.exists_weylGroup` (module
  `Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl`) gives a Weyl element `w` acting on
  weights by `χ ↦ σ.inv ≫ χ`. Perfectness of the root pairing implies that `w` acts on
  coweights by `y ↦ y ≫ σ.inv`. Thus `w⁻¹` acts by `y ↦ y ≫ σ.hom`, and the previous lemma
  applies to `w⁻¹`.

### Section `ConjugatingPoints` (namespace `Langlands.Endoscopy.TransferFactor`)

These hold for `F K : Type u` in any universe `u`. The first two are versions of the Library's
`EllipticSL2.torusIso_of_containment` and `EllipticSL2.exists_conjugatingIso_of_points` (module
`Langlands.Endoscopy.EllipticSL2.UpperConjugation`) in this generality, with the same proofs.

- `torusIso_of_points_containment hi hj h`. Over an algebraically closed field, if `i : T → G` is
  a maximal torus and every rational point of the maximal torus `j : Z → G` lies in the image of
  `T`, there is an isomorphism `e : T ≅ Z` with `e.hom ≫ j = i`. The torus `Z` is smooth, hence reduced
  (`SmoothReducedProof.isReduced_of_smooth_over_field`), so
  `SubgroupFunctor.exists_factor_of_algClosed_points` (module
  `Langlands.GroupScheme.Absolute.RationalSubgroupContainment`) gives `f : Z → T` with
  `f ≫ i = j`. Maximality of `Z` makes `f` an isomorphism, and taking `e = f⁻¹` gives the claim.
- `exists_conjugatingIso_of_rationalPoints i pin h hK hc`. Over algebraically closed `K`, with `G`
  smooth: if `i : Z → G` becomes a maximal torus after base change (`hK`) and every `K`-point of
  `Z` is `h x h⁻¹` for a rational point `x` of the pinned torus, there is an isomorphism `e` of
  the pinned torus onto `Z_K` with `IsConjugatingIso pin i h e`. Proof: apply the previous lemma to
  the conjugate maximal torus `inclusion ≫ Int(h)` and `B i`.
- `isMaximalTorus_baseChange_of_isConjugatingIso dH he`. If `IsConjugatingIso dH iH h e`, then
  `B iH` is a maximal torus. Proof: the pinned maximal torus composed with `Int(h)` is maximal, and
  equals `e ≫ B iH` (`ConjugatingIsoRoots.square`).
- `affinePointsTarget_injective_of_baseChange hK`. If `B i` is a maximal torus, `i` is injective
  on `K`-points: `B i` is a monomorphism.
- `exists_embed_of_isConjugatingIso dH he z`. If `e` is conjugation by `h`, every `K`-point of
  `T_H` maps to `h · Splitting.embed dH x · h⁻¹` for the rational point `x = e⁻¹(z)`.
- `exists_sub_eq_smul_of_conj_points dH he n hn ξ ξ' hξ k hk`. Let `e` be conjugation by `h_c`
  onto `T_{H,K}` and let `n ∈ H(K)` satisfy `n⁻¹ i_H(T_H(K)) n ⊆ i_H(T_H(K))`. If the cocharacters
  `ξ, ξ'` of `T_{H,K}` satisfy `i_H(ξ'(c)) = n i_H(ξ(c)) n⁻¹` for all `c ∈ Kˣ`, and
  `k ∣ ⟨α, ξ ≫ e.inv⟩` for every root `α` of the pinning, then
  `(ξ' ≫ e.inv) - (ξ ≫ e.inv) = k d` with `d` in the coroot span.
  The containment hypothesis puts every rational point of `T_{H,K}` in the image of the
  pinned torus under conjugation by `n h_c`. Thus `exists_conjugatingIso_of_rationalPoints`
  gives a conjugating isomorphism `e'` for `n h_c`. The lemma
  `isNormalizingPoint_of_isConjugatingIso` (module
  `Langlands.Endoscopy.TransferFactor.SplittingChangeReduction`) makes the comparison
  `e' ≪≫ e.symm` a normalizing automorphism, and `IsNormalizingPoint.exists_sub_eq_smul_of_dvd`
  applies to `ξ ≫ e.inv`. Finally `ξ ≫ e.inv ≫ e'.hom = ξ'` by `Splitting.eval_injective`,
  `Splitting.conjugating_eval` and injectivity on points.
- `exists_galoisTwist_sub_eq_smul dH hec heH heH' σ b k hk`. Let `e_H`, `e'_H` be conjugations by
  `h_H`, `h'_H` onto `T_{H,K}`, `T'_{H,K}`, `φ = e'_H⁻¹ ≫ e_H : X_*(T'_{H,K}) → X_*(T_{H,K})`, and
  `e_c` a conjugating isomorphism onto `T_{H,K}`. For `σ ∈ Gal(K/F)` and `b ∈ X_*(T'_{H,K})`, if
  `k ∣ ⟨α, e_c⁻¹ φ(σ b)⟩` for every root, then `e_c⁻¹ σ(φ b) - e_c⁻¹ φ(σ b) = k d` with
  `d` in the coroot span. Proof: on points, `φ` is conjugation by `g = h_H h'_H⁻¹`, and `g`
  carries `i_{H'}(T'_H(K))` onto `i_H(T_H(K))`; hence `σ(g) g⁻¹` normalizes `i_H(T_H(K))` and
  carries `φ(σ b)` to `σ(φ b)` on values (Galois equivariance of `Splitting.eval` and of
  `affinePointsTarget`), and `exists_sub_eq_smul_of_conj_points` applies with `n = σ(g) g⁻¹`.

### Section `Choice`

- `dualTorus_transport_eq_of_isConjugatingIso hdata hc heH`. For admissible choices `c` and any
  `eH` with `IsConjugatingIso dH c.inclusionH hH eH`,
  `jH (c.sT ∘ cocharacterTransport dH eH c.embedding) = D.s`. Proof: `hc.dualTorus_eq` and
  `hc.sT` give this for one conjugating isomorphism `eH₀`. By `cocharacterTransport_trans`,
  transport of `y` via `eH` equals transport of `y ≫ (eH ≪≫ eH₀.symm).hom` via `eH₀`.
  The difference `(y ≫ (eH ≪≫ eH₀.symm).hom) - y` lies in the coroot span
  (`sub_mem_corootSpan_of_isConjugatingIso`). By `apply_corootSpan_eq_one` the pullback of
  `c.sT` via the transport for `eH₀` is trivial there.
- `sT_galoisTwist_eq_one hdata hc heH heH' σ b hk0 hk x hx`. For admissible `c`, `eH` as above,
  `e'_H` conjugation onto a maximal torus `T'_H`, `φ = e'_H⁻¹ ≫ e_H`, `σ ∈ Gal(K/F)`,
  `b ∈ X_*(T'_{H,K})` and `k ≠ 0` dividing `⟨α, e'_H⁻¹ σ b⟩` for every root: if
  `k x = σ(φ b) - φ(σ b)` in `X_*(T_{H,K})`, then `c.sT(c.embedding_* x) = 1`. Proof:
  `exists_galoisTwist_sub_eq_smul` with `e_c = e_H` gives `k (e_H⁻¹ x) = k d` with `d` in the
  coroot span; the cocharacter lattice of the split pinned torus is torsion free, so
  `e_H⁻¹ x = d`, and `dualTorus_transport_eq_of_isConjugatingIso` with `apply_corootSpan_eq_one`
  gives `c.sT(c.embedding_* x) = 1`.
