# An automorphism preserving a hyperspecial subgroup and inverting a split torus of the model (statement)

Module `Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement` contains one
proposition definition and no proof:

- `Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement` (universe parameter
  `u`).

Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F` and `M` a model
of `G` over `𝒪[F]` whose special fibre is connected reductive, so that `K = M(𝒪[F])` is a
hyperspecial subgroup of `G(F)`. The statement says that there are

- a split torus `S` over `𝒪[F]` with a closed embedding `j : S → M` whose generic fibre
  `i : S_F → G` and special fibre are maximal split tori, and
- a continuous group automorphism `θ` of `G(F)` with continuous inverse, for the rational-point
  topology, such that `θ⁻¹(K) = K` and `θ(i(s)) = i(s)⁻¹` for every `s ∈ S(F)`.

## Provenance

The proposition is derived, not quoted. It packages the torus-inversion property of a Chevalley
involution that Gelfand's proof of the commutativity of the unramified Hecke algebra uses.

- Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*, Panoramas et Synthèses
  42–43 (2014), source `conrad-2014-reductive-group-schemes`, SHA-256
  `1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.
  **Exercise 7.3.6(i)** (PDF p. 264): for a split semisimple group `(G, T, M)` over a connected
  non-empty scheme, a positive system `Φ⁺` and a pinning, the Isomorphism Theorem and the duality
  between `g_a` and `g_{-a}` give an involution of `G` that restricts to inversion on `T` and
  swaps `Φ⁺` and `-Φ⁺` (a Chevalley involution). **Theorem 6.1.17** (the Isomorphism Theorem,
  PDF p. 197) identifies pinned split reductive groups up to isomorphism with based root data.
  **Corollary 5.2.14** (PDF p. 159): a reductive group over a henselian local ring with finite
  residue field is quasi-split and splits over a finite étale extension.
  **Proposition 7.2.11** (PDF p. 258) and its proof: over a non-empty scheme, a pinning of a split
  group `(G₀, T₀)` with base `Δ` defines a section `Θ = Aut(R, Δ) → Aut(G₀)` into the
  automorphisms preserving `T₀` and the Borel subgroup `B₀` of `Δ`, and twisting `G₀` by a
  `Θ`-valued 1-cocycle through this section gives a quasi-split inner form of any reductive group
  with root datum `R`. **Proposition 7.2.12** (PDF pp. 258–259): over a semi-local base, a
  reductive group has a unique quasi-split inner form up to isomorphism.
- Getz–Hahn, *An Introduction to Automorphic Representations* (2024), source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`: the definition of a maximal
  split torus of a smooth affine group scheme over `𝒪_F` (generic and special fibres maximal
  split), printed p. 549 (PDF p. 554), and the remark after Theorem 5.5.2 (printed p. 147, PDF
  p. 162) that Theorem 5.5.2 can in special cases be proved by a trick due to Gelfand.

A construction behind the statement, outlined here as motivation and not formalized in this
file:

1. **A pinned description of the model.** The model `M` is a reductive group scheme over the
   henselian local ring `𝒪[F]` with finite residue field (its fibres are connected reductive),
   hence quasi-split (Corollary 5.2.14). Let `R` be its root datum, fix a split reductive group
   `(G₀, T₀)` over `𝒪[F]` with root datum `R`, a base `Δ` with Borel subgroup `B₀ ⊇ T₀`, and a
   pinning, and let `Θ = Aut(R, Δ)`. The proof of Proposition 7.2.11 twists `G₀` by a 1-cocycle
   valued in `Θ`, acting through the section `Θ → Aut(G₀)` defined by the pinning, and obtains a
   quasi-split inner form of `M` with a Borel subgroup `B` and a maximal torus `T ⊆ B` coming from
   `B₀` and `T₀`. Since `𝒪[F]` is local, Proposition 7.2.12 identifies this form with `M`.
   Concretely, over a finite étale Galois splitting ring the pair `(B, T)` of `M` has a pinning
   whose simple-root generators are permuted by the descent action.
2. **Descent of the pinned opposition.** Let `w₀` be the longest element of the Weyl group for
   `Δ`. The automorphism `-w₀` of `(R, Δ)` is central in `Θ`: an automorphism preserving `Δ`
   preserves the positive roots, so it commutes with `w₀`, and `-1` is central. Its pinned lift
   `σ₀` (Theorem 6.1.17), the image of `-w₀` under `Θ → Aut(G₀)`, therefore commutes with the
   values of the cocycle and descends to an `𝒪[F]`-automorphism `σ` of `M` that preserves `B` and
   `T` and acts on `T` by `t ↦ w₀(t)⁻¹`.
3. **An integral representative of `w₀`.** As `w₀` is fixed by `Θ`, it is a section of the Weyl
   group scheme `N_M(T)/T`. The fibre of `N_M(T) → N_M(T)/T` over `w₀` is a smooth `T`-torsor. It
   has a point over the finite residue field by Lang's theorem, and this point lifts to `𝒪[F]` by
   Hensel's lemma. This gives `n₀ ∈ N_M(T)(𝒪[F])` with `σ(t) = n₀ t⁻¹ n₀⁻¹` for `t` in `T`.
4. **The automorphism and the torus.** `θ = Int(n₀⁻¹) ∘ σ` is an `𝒪[F]`-automorphism of `M`
   that inverts `T`. It maps `M(𝒪[F])` onto itself, and its generic fibre, transported to `G` by
   the generic isomorphism of the model, induces a homeomorphism of `G(F)` for the rational-point
   topology. Take `S` to be the maximal split subtorus of `T`. Its generic and special fibres are
   maximal split tori: the monodromy of the unramified torus `T` is the same on both fibres, and
   in a quasi-split group the maximal split subtorus of a maximal torus contained in a Borel
   subgroup is a maximal split torus. In particular `θ` inverts `i(S(F)) ⊆ T(F)`.

For split semisimple groups, the involution that Conrad constructs in Exercise 7.3.6(i) from a
pinning and its linked pinning of the opposite Borel subgroup has the same torus-inversion
property. The construction above does not claim to produce an automorphism in the conjugacy class
that the exercise specifies: different representatives `n₀` of `w₀` can give automorphisms that
are not conjugate under `M(𝒪[F])`.

## Setting and notation from the Library

The binders for `F`, `G` and `M`, the special-fibre hypothesis and the rational-point topology on
`G(F)` are those of `Langlands.Hecke.HyperspecialCornerCommutativityStatement` (module
`Langlands.Representation.Hecke.HyperspecialCornerCommutativityStatement`), whose Markdown explains
`IsNonarchimedeanLocalField`, `𝒪[F]`, `𝓀[F]`, `IsConnectedReductive`, `IntegralModel`,
`M.integralPoints` and `rationalPointTopology`. In addition:

- `S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))` with `IsSplitTorus S.toGrp`, and
  `j : S.toGrp ⟶ M.group` with `IsClosedSubgroup j`.
- The special fibre of `j` is `(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j`.
- `M.genericTorusMap S j` (module `Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus`)
  is the base change of `j` to `F` followed by `M.genericIso.hom`; it is the generic fibre `i`.
- `IsMaximalSplitTorus i` (module `Langlands.GroupScheme.Rational.SplitTorus`) says that the
  source of `i` is a split torus, `i` is a closed subgroup, and every factorization of `i` through
  another split closed subtorus is by an isomorphism.
- `rationalPoints G ≃ₜ* rationalPoints G` is Mathlib's type `ContinuousMulEquiv` of group
  isomorphisms that are homeomorphisms.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; a group scheme `G` over `Spec F` with `hG : IsConnectedReductive G`;
a model `M : IntegralModel ↥𝒪[F] F G`.

**Hypothesis.** The special fibre of `M` is connected reductive.

**Conclusion.** With the rational-point topology on `G(F)`, there exist
`S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))` and `j : S.toGrp ⟶ M.group` such that
`IsSplitTorus S.toGrp`, `IsClosedSubgroup j`, the special fibre of `j` is a maximal split torus,
`M.genericTorusMap S j` is a maximal split torus, and there is
`θ : rationalPoints G ≃ₜ* rationalPoints G` with
`θ ⁻¹' (M.integralPoints : Set (rationalPoints G)) = M.integralPoints` and
`θ (rationalPoints.map (M.genericTorusMap S j) s) = (rationalPoints.map (M.genericTorusMap S j) s)⁻¹`
for every `s` in the rational points of the base change of `S` to `F`.

## Remarks on the formalization

- **Only what Gelfand's argument uses.** The statement asks for an automorphism of the group
  `G(F)`, not of the model `M`, and does not require `θ` to be an involution. The equation
  `θ⁻¹(K) = K` is the hypothesis of `Langlands.Hecke.measurePreserving_of_preimage_eq` (module
  `Langlands.Representation.Hecke.GelfandTrick`).
- **Existence of the torus.** The torus is part of the conclusion. Its two maximality conditions
  are the definition of a maximal split torus of the model in Getz–Hahn, the tori for which
  Getz–Hahn Theorem B.5.4 (printed p. 550, PDF p. 555) gives the Cartan decomposition
  `G(F) = ⨆_λ K λ(ϖ) K`.
- **Quantifiers.** The proposition ranges over every nonarchimedean local field, every connected
  reductive `G` and every model with connected reductive special fibre, with no splitness
  hypothesis and no restriction on the residue characteristic.

## Use

If `G(F) = K · i(S(F)) · K` for the torus of the conclusion, then `θ(g) ∈ K g⁻¹ K` for every
`g ∈ G(F)`: for `g = k₁ i(s) k₂` one has `θ(g) = (θ(k₁) k₂) g⁻¹ (k₁ θ(k₂))`. This is the
hypothesis of `Langlands.Hecke.HeckeAlgebra.Corner.mul_comm_of_measurePreserving`, which then
gives the commutativity of the unramified Hecke algebra. This file states the existence of `θ` and
does not prove it.
