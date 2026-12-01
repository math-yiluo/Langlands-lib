# Galois-stable pinnings and an integral pinned automorphism of a hyperspecial model (statement)

Module `Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningStatement` contains one
proposition definition and no proof:

- `Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningStatement` (universe parameter
  `u`).

It also declares a local instance, `hyperspecialGaloisPinningBaseChangeAffine`, which records that
the base change of an affine group scheme along a field extension is affine; it is needed to form
pinnings and Lie algebras of `G_E`. The file adds no axioms.

In words: let `F` be a nonarchimedean local field, `G` a connected reductive group over `F` and
`M` a model of `G` over `𝒪[F]` whose special fibre is connected reductive. Then there are a
maximal split torus `S` of the model, a commutative group `T` over `F` containing the generic
fibre of `S`, a finite Galois extension `E/F` with an integral subring `A` of `E` meeting `F` in
`𝒪[F]`, two pinnings of `G_E` on `T_E` for opposite bases whose simple-root vectors are permuted
by the Galois group, and an automorphism `ψ` of `G_E` lifting the negation of the root datum from
the first pinning to the second, which extends to an automorphism of the model `M_A`.

## Notation from the Library

The binders for `F`, `G` and `M`, and the special-fibre hypothesis, are those of
`Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement` (module of the same
name), whose Markdown explains `IsNonarchimedeanLocalField`, `𝒪[F]`, `𝓀[F]`,
`IsConnectedReductive`, `IntegralModel`, `IsSplitTorus`, `IsClosedSubgroup`,
`IsMaximalSplitTorus` and `M.genericTorusMap S jS` (the base change of `jS` to `F` followed by
`M.genericIso.hom`). In addition:

- `GroupScheme.baseChange (algebraBaseMap F E)` and `CommGroupScheme.baseChange (algebraBaseMap F E)`
  are base change from `Spec F` to `Spec E`; below `G_E`, `T_E` and `j_E` denote images.
- `SplitPinning` (module `Langlands.GroupScheme.Reductive.Pinning`) bundles connected
  reductivity of the group, a split maximal torus `p.inclusion : p.torus ⟶ G_E`, a finite reduced
  root datum `p.rootDatum` on the actual character and cocharacter lattices of `p.torus` that is
  the root datum of the group (`IsRootDatumOf`), a base `p.base`, and a `RootPinning`
  `p.pinning`: linear trivializations of the simple-root weight spaces of the Lie algebra. The
  vector `p.pinning.rootVector a` is the image of `1` at the simple root `a`.
- `negBase p.base` (module `Langlands.GroupScheme.SplitExistence.Opposite`) is the image of the base
  under the negation automorphism `negEquiv` of the root datum, the opposite base `-b`. For a
  simple root `a` of `-b`, `ChevalleyData.negSimple a` is the simple root `-a` of `b`.
- `Lie.baseChangeGaloisEquiv F E G σ` (module `Langlands.GroupScheme.Lie.WeightSupportGalois`) is
  the canonical `σ`-semilinear automorphism of the Lie kernel of `G_E` for `σ ∈ Gal(E/F)`.
- `Lie.targetMapLinear f (CommRingCat.of E)` (module `Langlands.GroupScheme.Lie.KernelTargetMaps`)
  is the linear differential of a homomorphism `f` on Lie kernels.
- `CommGroupScheme.groupHom (-𝟙 T)` is the inversion endomorphism of a commutative group scheme
  `T`, the negative of the identity in the preadditive category of commutative group schemes.
- `M.baseChange A E` (module `Langlands.GroupScheme.IntegralModel.BaseChange`) is the model of
  `G_E` over `A` obtained by base change of `M.group` along `𝒪[F] → A`, with the generic
  identification induced by `M.genericIso`; it requires `IsFractionRing A E` and the scalar
  towers `𝒪[F] → A → E` and `𝒪[F] → F → E`.
- `(M.baseChange A E).Iso (M.baseChange A E) ψ` (module
  `Langlands.GroupScheme.IntegralModel.Iso`) is the type of automorphisms of the group scheme
  `M_A` whose generic fibre, transported along the generic identification, is `ψ`.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; a group scheme `G` over `Spec F` with
`hG : IsConnectedReductive G`; a model `M : IntegralModel ↥𝒪[F] F G`.

**Hypothesis.** The special fibre `(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj
M.group` is connected reductive.

**Conclusion.** There exist:

1. `S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))` and `jS : S.toGrp ⟶ M.group` with
   `IsSplitTorus S.toGrp`, `IsClosedSubgroup jS`, the special fibre of `jS` a maximal split
   torus and `M.genericTorusMap S jS` a maximal split torus. These are the torus conditions of
   `HyperspecialTorusInversionStatement`.
2. `T : CommGroupScheme (Spec (CommRingCat.of F))`, `j : T.toGrp ⟶ G` and a morphism
   `s : S_F ⟶ T` from the base change of `S` to `F`, with
   `CommGroupScheme.groupHom s ≫ j = M.genericTorusMap S jS`.
3. Types `E A : Type u` with `E` a field, `A` a commutative domain, algebras `F → E`,
   `𝒪[F] → A`, `A → E`, `𝒪[F] → E`, `IsFractionRing A E`, the scalar towers
   `IsScalarTower ↥𝒪[F] A E` and `IsScalarTower ↥𝒪[F] F E`, `FiniteDimensional F E` and
   `IsGalois F E`, such that for every `x : F` the image of `x` in `E` lies in the image of `A`
   if and only if `x` lies in `𝒪[F]`.
4. A split pinning `p` of `G_E`, an isomorphism `eT : p.torus ≅ T_E`, a root pinning
   `Y : RootPinning p.inclusion p.rootDatum (negBase p.base)` and `ψ : G_E ≅ G_E` such that
   - `p.inclusion = CommGroupScheme.groupHom eT.hom ≫ j_E`;
   - for every `σ ∈ Gal(E/F)` and every simple root `a` of `p.base` there is a simple root `a'`
     of `p.base` with `Lie.baseChangeGaloisEquiv F E G σ (p.pinning.rootVector a) =
     p.pinning.rootVector a'`, and the same for the vectors of `Y` and the base `negBase p.base`;
   - `p.inclusion ≫ ψ.hom = CommGroupScheme.groupHom (-𝟙 p.torus) ≫ p.inclusion`;
   - for every simple root `a` of `negBase p.base`,
     `Lie.targetMapLinear ψ.hom (CommRingCat.of E)
     (p.pinning.rootVector (ChevalleyData.negSimple a)) = Y.rootVector a`;
   - `Nonempty ((M.baseChange A E).Iso (M.baseChange A E) ψ)`.

The conditions on `p`, `Y` and `ψ` in item 4, other than the last, are the hypotheses of a Galois
descent criterion over `E/F`: by the uniqueness in the Isomorphism Theorem they force `ψ` to be
Galois-equivariant, so that `ψ` descends to an automorphism of `G` over `F` inverting `T`. That
descent is not part of this proposition.

## Provenance

The proposition is derived from published results; the Lean form is not quoted from a source.
Source: B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*, Panoramas et
Synthèses 42–43 (2014), source `conrad-2014-reductive-group-schemes`, SHA-256
`1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.

- **Corollary 5.2.14** (PDF p. 159): a reductive group over a henselian local ring with finite
  residue field is quasi-split and splits over a finite étale extension.
- **Proposition 7.2.11** (PDF p. 258) and its proof: let `(G₀, T₀)` be a split reductive group
  over a non-empty scheme with root datum `R`, and let `G` be a reductive group over the same
  scheme whose geometric fibres all have root datum `R`. Then `G` has a quasi-split inner form
  `G′`, with a Borel subgroup containing a maximal torus. The proof chooses a base `∆` and a
  pinning of `G₀`, which defines a section `Θ = Aut(R, ∆) → Aut(G₀)` landing in the
  automorphisms preserving `T₀` and the Borel subgroup `B₀` of `∆`, and obtains `G′` by
  twisting `G₀` through this section by the image in `H¹(S_ét, Θ)` of the class of `G`.
  **Proposition 7.2.12** (PDF pp. 258–259): over a semi-local base the quasi-split inner form is
  unique up to isomorphism.

  Application over `𝒪[F]`: its spectrum is connected, so the geometric fibres of a reductive
  group over `𝒪[F]` all have one root datum `R`; take `G₀` the split group over `𝒪[F]` with
  datum `R`. A quasi-split reductive group over `𝒪[F]` is its own quasi-split inner form, so by
  Proposition 7.2.12 it is isomorphic to the pinned twist of `G₀` above. Over a finite étale
  Galois ring trivializing the `Θ`-valued cocycle, its Borel pair therefore has a pinning whose
  simple-root generators are permuted by the descent action.
- **Theorem 6.1.17** (the Isomorphism Theorem, PDF p. 197): every isomorphism of based root data
  lifts to a unique isomorphism of pinned split reductive groups over a non-empty scheme.
- **Exercise 7.3.6(i)** (PDF p. 264): for a split semisimple group over a connected non-empty
  scheme with a pinning `{X_a}` of a base, the Isomorphism Theorem applied to the negation of the
  root datum, with the linked pinning `{X_{-a}}` of the opposite base (`X_{-a}` the dual
  trivialization of `g_{-a}`), gives an involution restricting to inversion on the torus (a
  Chevalley involution).

Why it holds (outline, not formalized in this file):

1. A model with connected reductive fibres over the complete discrete valuation ring `𝒪[F]` is a
   reductive group scheme. It is quasi-split by Corollary 5.2.14: it has a Borel subgroup `B` with
   a maximal torus `T₀ ⊆ B` over `𝒪[F]`. Take `S` to be the maximal split subtorus of `T₀`; its
   two fibres are maximal split tori, as recalled in the Markdown of
   `HyperspecialTorusInversionStatement`. Take `T` to be the generic fibre of `T₀`, `j` its
   inclusion and `s` the inclusion of `S_F`.
2. The torus `T₀` splits over the ring of integers `A` of a finite unramified Galois extension
   `E/F`; then `A` is a domain with fraction field `E` and `A ∩ F = 𝒪[F]`. Over `A`, the Borel
   pair `(B, T₀)` and the opposite Borel pair have pinnings whose simple-root vectors are permuted
   by `Gal(E/F)`: the Galois group permutes the simple roots, and on each orbit a generator of a
   simple root line fixed by the stabilizer exists by Galois descent for the unramified extension
   (Hilbert 90). This is the pinned description of a quasi-split group given by Propositions
   7.2.11–7.2.12. Their generic fibres are `p` and `Y`.
3. The Isomorphism Theorem over the connected base `Spec A` lifts the negation of the root datum,
   which carries the base of `B` to that of the opposite Borel subgroup, to an automorphism of
   `M_A` carrying the first pinning to the second. Its generic fibre is `ψ`, which then satisfies
   the pinned conditions of item 4, with `Y` the generic fibre of the integral pinning of the
   opposite base. For a split semisimple group, choosing the second pinning to be the linked
   dual of the first gives Conrad's construction in Exercise 7.3.6(i).

The proposition asks for the opposite root pinning `Y` together with `ψ`, satisfying the Galois
and integral conditions jointly; the integral condition restricts the choice of `Y`. For
example, take the split `SL₂` model over `ℤ₃` with the diagonal torus, `F = E = ℚ₃` and
`A = ℤ₃`, the vector `E₁₂` for the positive simple root and `3E₂₁` for its negative. Both choices
are Galois-stable, and conjugation by the matrix with rows `(0, 1)` and `(3, 0)` inverts the
torus and carries `E₁₂` to `3E₂₁` over `ℚ₃`. No automorphism of the model does so: its
differential is invertible on the Lie lattice over `ℤ₃`, while `E₁₂` is nonzero modulo `3` and
`3E₂₁` is zero modulo `3`.

## Remarks on the formalization

- **Only what the descent needs.** The proposition records the integral form of `ψ` and the
  intersection condition `A ∩ F = 𝒪[F]`. If `ψ` descends to an automorphism `φ` of `G` over `F`,
  these give that `φ` maps `M(𝒪[F])` onto itself: a point of `G(F)` is integral exactly when its
  image in `G(E)` is an integral point of `M.baseChange A E`, and `ψ` preserves those. The
  proposition does not include the Galois descent of `ψ`. The pinning `p` itself is not required
  to come from an integral pinning.
- **Quantifiers.** The proposition ranges over every nonarchimedean local field, every connected
  reductive `G` and every model with connected reductive special fibre, with no splitness
  hypothesis and no restriction on the residue characteristic.

This file states the proposition and does not prove it.
