# Cartan decomposition at a hyperspecial subgroup relative to a split torus of the model (statement)

Module `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement` contains one
proposition definition and no proof:

- `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement` (universe parameter `u`).

Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F` and `M` a
model of `G` over `𝒪[F]` whose special fibre is connected reductive, so that `K = M(𝒪[F])` is a
hyperspecial subgroup of `G(F)`. Let `S` be a split torus over `𝒪[F]` with a closed embedding
`j : S → M` whose generic and special fibres are maximal split tori. The statement says that
`G(F) = K · i(S(F)) · K`, where `i : S_F → G` is the generic fibre of `j`: every `g ∈ G(F)` is
`k₁ · i(s) · k₂` with `k₁, k₂ ∈ K` and `s ∈ S(F)`.

## Source

Getz–Hahn, *An Introduction to Automorphic Representations, with a view toward trace formulae*
(Graduate Texts in Mathematics 300, Springer, 2024), source
`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Appendix B.5 ("Addenda in
the hyperspecial case"), which works with an unramified `G` and a model `𝒢` of `G` over `𝒪_F`
with reductive fibres:

- **Definition before Lemma B.5.3** (printed p. 549, PDF p. 554). For a smooth affine group
  scheme `H` of finite type over `𝒪_F`, a torus `T ≤ H` is a *maximal split torus* if its generic
  and special fibres are maximal split tori of the generic and special fibres of `H`.
- **Lemma B.5.3** (same page). If the special fibre of `H` is connected, any two maximal split
  tori of `H` are `H(𝒪_F)`-conjugate.
- **Theorem B.5.4** (the Cartan decomposition, printed p. 550, PDF p. 555). Let `T` be a maximal
  split torus of `𝒢` and `B ≥ T_F` a Borel subgroup of `G`. Then
  `G(F) = ⨆_λ 𝒢(𝒪_F) λ(ϖ) 𝒢(𝒪_F)`, the disjoint union over the cocharacters `λ ∈ X_*(T_F)` that
  are dominant with respect to `B`.

The less precise Theorem 5.5.3 (printed p. 147, PDF p. 162) refers to Theorem B.5.4. The October
2026 authors' errata, source `getz-hahn-2024-errata-2026-10`, SHA-256
`e641ec2a5485443f792935afe5ae4940323755968f784ce290a96d9cd76fc1c2`, have no entry for
Appendix B.

## Setting and notation from the Library

The binders for `F`, `G` and `M` and the special-fibre hypothesis are those of
`Langlands.Hecke.HyperspecialCornerCommutativityStatement` (module
`Langlands.Representation.Hecke.HyperspecialCornerCommutativityStatement`); its Markdown explains
`IsNonarchimedeanLocalField`, `𝒪[F]`, `𝓀[F]`, `IsConnectedReductive`, `IntegralModel` and
`M.integralPoints`. In addition:

- `S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))` with `IsSplitTorus S.toGrp`, and
  `j : S.toGrp ⟶ M.group` with `IsClosedSubgroup j`: a split `𝒪[F]`-torus embedded in the model as
  a closed subgroup.
- The special fibre of `j` is `(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j`, with
  source the base change of `S` to `𝓀[F]`.
- `M.genericTorusMap S j` (module `Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus`)
  is the base change of `j` to `F` followed by the generic identification `M.genericIso.hom` of the
  model with `G`; it is the generic fibre `i : S_F → G`.
- `IsMaximalSplitTorus i` (module `Langlands.GroupScheme.Rational.SplitTorus`), for a
  homomorphism `i` from a commutative group scheme over a field, says that the source is a split
  torus, `i` is a closed subgroup, and every factorization of `i` through another split closed
  subtorus is by an isomorphism. The two maximality hypotheses make `(S, j)` a maximal split torus
  of the model in the sense of Getz–Hahn. The same binders appear in
  `Langlands.GroupScheme.IntegralModel.ResidueSplitTorusGenericLiftStatement`.
- `rationalPoints.map (M.genericTorusMap S j)` is the induced homomorphism `S(F) → G(F)`.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; a group scheme `G` over `Spec F`; a model
`M : IntegralModel ↥𝒪[F] F G`; a commutative group scheme `S` over `Spec 𝒪[F]` and a homomorphism
`j : S.toGrp ⟶ M.group`.

**Hypotheses.** `IsConnectedReductive G`; the special fibre of `M` is connected reductive;
`IsSplitTorus S.toGrp`; `IsClosedSubgroup j`; the special fibre of `j` is a maximal split torus;
`M.genericTorusMap S j` is a maximal split torus.

**Conclusion.** For every `g : rationalPoints G` there are `k₁ ∈ M.integralPoints`,
`k₂ ∈ M.integralPoints` and `s` in the rational points of the base change of `S` to `F` with
`g = k₁ * rationalPoints.map (M.genericTorusMap S j) s * k₂`.

## Remarks on the formalization

- **Covering part only.** Theorem B.5.4 also asserts that the double cosets of the dominant
  `λ(ϖ)` are pairwise disjoint. The statement keeps only the covering `G(F) = K · i(S(F)) · K`.
- **Representatives.** For a cocharacter `λ ∈ X_*(S_F)` the point `λ(ϖ)` lies in `i(S(F))`, so the
  covering in Theorem B.5.4 implies the conclusion. The conclusion does not mention the Borel
  subgroup `B` or dominance, which only select one representative in each double coset.
- **The torus.** The torus `T` of Theorem B.5.4 is a maximal split torus of the model, so its
  generic fibre is split. Here `S` is required to be a split torus over `𝒪[F]`, embedded in `M` as
  a closed subgroup. The statement is asserted for every such `(S, j)`, as in Theorem B.5.4.
- **Quantifiers.** The proposition ranges over every nonarchimedean local field, every connected
  reductive `G` and every model with connected reductive special fibre. It assumes no splitness of
  `G` and no restriction on the residue characteristic.

## Use and provenance

The statement is the covering part of Getz–Hahn Theorem B.5.4, with the hyperspecial subgroup
written as `M.integralPoints` and the maximal split torus of the model as the pair `(S, j)`. It
is one input of Gelfand's proof of
`Langlands.Hecke.HyperspecialCornerCommutativityStatement`. If a continuous automorphism `θ` of
`G(F)` maps `K` onto itself and inverts every point of `i(S(F))` (a Chevalley involution adapted to
the model), then for `g = k₁ i(s) k₂` one has `θ(g) = (θ(k₁) k₂) g⁻¹ (k₁ θ(k₂)) ∈ K g⁻¹ K`, which
is the hypothesis of `Langlands.Hecke.HeckeAlgebra.Corner.mul_comm_of_measurePreserving` (module
`Langlands.Representation.Hecke.GelfandTrick`). This file states the Cartan decomposition and does
not prove it.
