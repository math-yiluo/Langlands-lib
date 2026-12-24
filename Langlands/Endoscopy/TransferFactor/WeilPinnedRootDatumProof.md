# Proof: the admissible embedding identifies the root data (Weil-type group)

The module `Langlands.Endoscopy.TransferFactor.WeilPinnedRootDatumProof` proves
`Weil.DeltaIIITwoChoiceRootDatumStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilPinnedReduction`) as the theorem
`Langlands.Endoscopy.TransferFactor.Weil.deltaIIITwoChoiceRootDatum`, at universe `u`, with no
hypotheses beyond those of the statement.

The statement concerns the data of `Weil.IsQuasiSplitTransferData` and admissible choices `c`
for a pair `(γ_H, γ_G)`. It asks for equivalences of root pairings
`e_G : dG.rootDatum.flip ≃ c.rootDatum.flip` and `e_H : dH.rootDatum.flip ≃ c.rootDatumH.flip`
such that `c.dualTorus t = jH (t ∘ e_G ∘ ℓ)` and `c.dualTorus t = jH (t ∘ e_H)` for every
`t ∈ T̂ = Hom(X_*(T_K), ℂ^×)`. This is the identification of root data in Langlands–Shelstad, *On
the definition of transfer factors*, Math. Ann. 278 (1987), §1.2 (dual group data and the
endoscopic datum) and §1.3 (admissible embeddings `T_H → T` transport the roots of `H` and their
coroots, after the pairs `(B_H, T_H)` and `(B, T)` are aligned with the splittings).

## Two lemmas on lattices

The namespace `Weil.RootDatumChoice` holds two general theorems.

* `exists_equiv_of_weightEquiv`: let `P`, `Q` be root pairings over `ℤ`, `f` a linear
  equivalence of their weight lattices and `σ` a bijection of their index sets with
  `f(α_i) = β_{σ i}` and `⟨f m, β_{σ i}^∨⟩ = ⟨m, α_i^∨⟩` for all `i` and `m`. Then there is an
  equivalence of root pairings `P ≃ Q` whose weight map is `f`. Its coweight map is the transpose
  of `f` through the two perfect pairings, as in Mathlib's `RootPairing.Equiv.mk'`. There the
  coroot condition comes from a root-system hypothesis. Here it is a hypothesis of the theorem.
* `bijective_of_dualTorus`: let `ℓ : Y_H → Y` be a homomorphism of abelian groups, and let
  `j_G : Hom(Y, ℂ^×) → GL_n(ℂ)` and `j_H : Hom(Y_H, ℂ^×) → GL_n(ℂ)` be injective homomorphisms
  with `j_H(t ∘ ℓ) = j_G(t)` and every `j_H(s)` of the form `j_G(t)`. Then `ℓ` is bijective. For
  injectivity, `s = t ∘ ℓ` for every character `s` of `Y_H`, and characters with values in `ℂ^×`
  separate points (`Cover.eq_of_forall_dualPoint_eq`). For surjectivity, a character of
  `Y ⧸ ℓ(Y_H)` gives a character `t` of `Y` with `t ∘ ℓ = 1`, so `j_G(t) = 1` and `t = 1`. Hence
  the class of every `y ∈ Y` in `Y ⧸ ℓ(Y_H)` is `0`.

## The `G` side

The field `admissible` of `IsQuasiSplitChoice` gives conjugating isomorphisms `e : T̄ ≅ T_K`
(by `h ∈ G(K)`) and `e'_H : T̄_H ≅ T_{H,K}` (by `h'_H ∈ H(K)`) with
`f ∘ e'_H ∘ y = e ∘ ℓ(y)` on cocharacters `y`, where `f : T_H → T` is the embedding of `c`. The field
`dualTorus_eq` gives a second conjugating isomorphism `e_H : T̄_H ≅ T_{H,K}` (by `h_H ∈ H(K)`)
with `c.dualTorus t = jH (t ∘ τ)` for `τ(y) = f ∘ e_H ∘ y`. Each conjugating isomorphism gives a
commuting square with an inner automorphism (`ConjugatingIsoRoots.square`).

1. The automorphism `σ = e'_H⁻¹ ∘ e_H` of `T̄_H` is induced by the point `h'_H⁻¹ h_H`, so it
   normalizes the pinned torus of `H` (`groupHom_inv_comp_eq_of_comp_eq`, `innerIso_mul_hom`).
2. The homomorphism `L = e⁻¹ ∘ f ∘ e'_H : T̄_H → T̄` satisfies `L ∘ y = ℓ(y)`. By the root
   correspondence `Weil.endoscopicRootCorrespondence`, `L` carries each coroot `β_j^∨` of the pinning
   of `H` to a coroot `α_a^∨` of the pinning of `G`, with `⟨α_a, L ∘ y⟩ = ⟨β_j, y⟩`. Then
   `exists_normalizingPoint_comp_eq_of_coroots` gives an automorphism `θ` of `T̄`, induced by a
   point `n` normalizing the pinned torus of `G`, with `L ∘ σ = θ ∘ L`.
3. Put `E = e ∘ θ : T̄ ≅ T_K`. Then `f ∘ e_H = E ∘ L`, so `τ(y) = E ∘ ℓ(y)`, and `E` is induced by
   the point `h n`. `IsRootDatumOf.torusTransport` shows that the pinned root datum of `G`
   transported along `E` is a root datum of `T_K` in `G_K`. The torus `T_K` is split and maximal
   because it is conjugate to `T̄`. Uniqueness of root data (`rootDatumUniqueness`) then gives a
   bijection `g` from the root indices of the pinning of `G` to those of `c.rootDatum`, with
   `c.root(g a) = α_a ∘ E⁻¹` and `c.coroot(g a) = E ∘ α_a^∨`.
4. `exists_equiv_of_weightEquiv`, applied to the flipped pairings with the weight equivalence
   `y ↦ E ∘ y` and the index bijection `g`, gives `e_G`. The pairing condition is
   `⟨α_a ∘ E⁻¹, E ∘ m⟩ = ⟨α_a, m⟩` (`latticePairing_congr`). Since `e_G(ℓ(y)) = E ∘ ℓ(y) = τ(y)`,
   the condition on `c.dualTorus` follows from `dualTorus_eq`.

## The `H` side

1. The pinned dual groups in the fields `dualG` and `dualH` of the data give `jG` and `jH`, both
   injective, with `jH(t ∘ ℓ) = jG(t)` (`IsCompatibleDualTori`). Each `jH(s)` lies in `Ĥ ⊆ Ĝ` and
   commutes with every `jG(t) = jH(t ∘ ℓ)`, so the centralizer condition of the dual group data of
   `G` puts it in the image of `jG`. By `bijective_of_dualTorus`, `ℓ` is bijective. So is
   `τ = (y ↦ E ∘ y) ∘ ℓ`.
2. For a root index `j` of `H` let `a` be the index of step 2 above. Perfectness of the pairing
   gives `α_a ∘ L = β_j`, so `(α_a ∘ E⁻¹) ∘ f = β_j ∘ e_H⁻¹`. This character is a root of
   `T_{H,K}` in `H_K`, by `IsRootDatumOf.torusTransport` for `e_H`. So the root `c.root(g a)` of
   `G` lies in `rootFinsetFrom`. By the field `rootsH`, it is a root of `c.rootDatumH`, say with
   index `k j`. By the field `rootSubpairing`, the coroot of `k j` is `c.coroot(g a)`.
3. `k` is injective: `k j = k j'` gives `c.root(g a) = c.root(g a')` for the indices `a`, `a'`
   attached to `j`, `j'`, so `a = a'` and `β_j = α_a ∘ L = β_{j'}`. It is surjective: each root `γ` of `c.rootDatumH` lies in `rootFinsetFrom`, so `γ ∘ f` is a root of
   `T_{H,K}`, of the form `β_j ∘ e_H⁻¹`, and `γ ∘ f = (c.root(g a)) ∘ f`. Precomposition with `f`
   is injective on characters of `T_K`, because `τ` is surjective and the pairing is perfect. Hence
   `γ = c.rootH(k j)`.
4. `exists_equiv_of_weightEquiv`, applied to the flipped pairings with the weight equivalence
   `τ` and the index bijection `k`, gives `e_H`. The root condition is
   `τ(β_j^∨) = E ∘ ℓ(β_j^∨) = E ∘ α_a^∨ = c.coroot(g a)`. For the pairing condition, the pairing of
   `c.rootDatumH` is that of `c.rootDatum` (`rootSubpairing`), and
   `⟨c.root(g a), τ m⟩ = ⟨α_a, ℓ(m)⟩ = ⟨β_j, m⟩`. The condition on `c.dualTorus` is `dualTorus_eq`.
