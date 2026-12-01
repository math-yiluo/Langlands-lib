# The centralizer of a maximal split torus of a hyperspecial model (statement)

Module `Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement` contains
one proposition definition and no proof:

- `Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement` (universe
  parameter `u`).

Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F` and `M` a model
of `G` over `𝒪[F]` whose special fibre is connected reductive, so that `K = M(𝒪[F])` is a
hyperspecial subgroup of `G(F)`. Let `S` be a split torus over `𝒪[F]` with a closed embedding
`j : S → M` whose generic fibre `i : S_F → G` and special fibre are maximal split tori. The
statement says that every `z ∈ G(F)` that centralizes `i` is `z = k · i(s)` with `k ∈ K` and
`s ∈ S(F)`. Writing `Z` for the centralizer of `i(S_F)` in `G`, this is
`Z(F) = (Z(F) ∩ K) · i(S(F))`.

## Setting and notation from the Library

The binders for `F`, `G`, `M`, `S` and `j` and the four hypotheses on them are exactly those of
`Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement` (module
`Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`), whose Markdown explains
`IsNonarchimedeanLocalField`, `𝒪[F]`, `𝓀[F]`, `IsConnectedReductive`, `IntegralModel`,
`M.integralPoints`, the special fibre of `j`, `M.genericTorusMap S j` and `IsMaximalSplitTorus`.
In addition:

- `centralizerPoints i` (module `Langlands.GroupScheme.Torus.Maximal`), for a homomorphism
  `i : T ⟶ G` of group schemes over a base `X`, is the subgroup of the sections
  `Over.mk (𝟙 X) ⟶ G.X` consisting of the `n` with `i ≫ (G.innerIso n).hom = i`: conjugation by
  `n` fixes `i`. Over `X = Spec F` these sections are the rational points `rationalPoints G`
  (module `Langlands.GroupScheme.Rational.Characters`), so `centralizerPoints i` is the group of
  points of `G(F)` centralizing `i`.
- `rationalPoints.map (M.genericTorusMap S j)` is the induced homomorphism `S(F) → G(F)`.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; a group scheme `G` over `Spec F`; a model
`M : IntegralModel ↥𝒪[F] F G`; a commutative group scheme `S` over `Spec 𝒪[F]` and a homomorphism
`j : S.toGrp ⟶ M.group`.

**Hypotheses.** `IsConnectedReductive G`; the special fibre of `M` is connected reductive;
`IsSplitTorus S.toGrp`; `IsClosedSubgroup j`; the special fibre of `j` is a maximal split torus;
`M.genericTorusMap S j` is a maximal split torus.

**Conclusion.** For every `z ∈ centralizerPoints (M.genericTorusMap S j)` there are
`k ∈ M.integralPoints` and `s` in the rational points of the base change of `S` to `F` with
`z = k * rationalPoints.map (M.genericTorusMap S j) s`.

## Provenance

The proposition is derived, not quoted. It combines the following results.

- Getz–Hahn, *An Introduction to Automorphic Representations, with a view toward trace formulae*
  (Graduate Texts in Mathematics 300, Springer, 2024), source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Appendix B.5, printed
  p. 549 (PDF p. 554). For the model `𝒢` of an unramified `G` with reductive fibres:
  **Lemma B.5.1** gives a Borel subgroup scheme `ℬ` of `𝒢` and a maximal torus `𝒯 ≤ ℬ`;
  **Lemma B.5.2** says that `𝒯(𝒪_F) = 𝒯(F) ∩ 𝒢(𝒪_F)` is a maximal compact subgroup of `𝒯(F)`;
  the **definition before Lemma B.5.3** calls a torus of a smooth affine `𝒪_F`-group scheme a
  maximal split torus when its generic and special fibres are maximal split tori. The October 2026
  authors' errata, source `getz-hahn-2024-errata-2026-10`, SHA-256
  `e641ec2a5485443f792935afe5ae4940323755968f784ce290a96d9cd76fc1c2`, have no entry for
  Appendix B.
- Borel, *Automorphic L-functions*, in *Automorphic Forms, Representations and L-Functions*,
  Proc. Sympos. Pure Math. 33, part 2 (1979), source `borel-1979-automorphic-l-functions`,
  SHA-256 `c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`, **9.5** (printed
  pp. 42–43, PDF pp. 51–52). For a torus `T` over a nonarchimedean local field `k` that splits
  over an unramified extension, with greatest compact subgroup `°T(k)` and greatest `k`-split
  subtorus `T_d`, one has `T(k)/°T(k) ≅ X_*(T)^{Γ} = X_*(T_d)`; equivalently, the inclusion
  `T_d ⊆ T` induces an isomorphism `T_d(k)/°T_d(k) → T(k)/°T(k)`.

How these give the proposition (an outline, not formalized in this file):

1. The centralizer of `S` in the model is a maximal torus `𝒯` of the model. Its special fibre is
   the centralizer of the maximal split torus `S_{𝓀[F]}` of the connected reductive group
   `M_{𝓀[F]}` over the finite field `𝓀[F]`, which is quasi-split, so this centralizer is a maximal
   torus. A reductive group scheme over `𝒪[F]` whose special fibre is a torus is a torus.
2. The generic fibre `T = 𝒯_F` is the centralizer `Z` of `i(S_F)` in `G`, and it splits over an
   unramified extension of `F` because `𝒯` is a torus over `𝒪[F]`. Its greatest split subtorus
   contains `i(S_F)`, and equals it because `i(S_F)` is a maximal split torus of `G`.
3. By Borel 9.5, `T(F) = °T(F) · i(S(F))`. The greatest compact subgroup `°T(F)` is
   `𝒯(𝒪[F]) = T(F) ∩ K` (compare Getz–Hahn Lemma B.5.2), and it lies in `K = M(𝒪[F])`.

So every `z ∈ Z(F)` is `k · i(s)` with `k ∈ T(F) ∩ K` and `s ∈ S(F)`.

## Remarks on the formalization

- **The form of the conclusion.** Only the inclusion `Z(F) ⊆ K · i(S(F))` is stated; the
  reverse inclusion `(Z(F) ∩ K) · i(S(F)) ⊆ Z(F)` holds because `i(S(F))` centralizes `i`. Points
  of `Z(F)` are read as the points of `G(F)` centralizing the homomorphism `i`, through
  `centralizerPoints`.
- **Use.** For the Cartan decomposition at `K`, the proposition reduces `G(F) = K · Z(F) · K` to
  `G(F) = K · i(S(F)) · K`, the covering in
  `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`.
- **The role of the hypotheses.** Without a hyperspecial model the analogous decomposition can
  fail. For `G = GL_1(D)` with `D` a central division algebra of degree `d > 1` over `F`, the
  maximal split torus is the centre `𝔾_m`, its centralizer is all of `G`, and
  `D^× ≠ 𝒪_D^× · F^×`: a uniformizer of `D` has reduced norm of valuation `1`, while the reduced
  norms of the elements of `𝒪_D^× · F^×` have valuations in `dℤ`. Such a group is not
  quasi-split, so it has no model with connected reductive special fibre.
- **Quantifiers.** The proposition ranges over every nonarchimedean local field, every connected
  reductive `G`, every model with connected reductive special fibre and every maximal split torus
  of the model, with no splitness hypothesis on `G` and no restriction on the residue
  characteristic.
