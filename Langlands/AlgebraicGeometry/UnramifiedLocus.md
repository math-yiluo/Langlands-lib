# The unramified locus of a morphism of schemes and base change

Module `Langlands.AlgebraicGeometry.UnramifiedLocus`, namespace
`Langlands.AlgebraicGeometry.UnramifiedLocus`. The module defines the open subset of the source
of a morphism of schemes on which the morphism is formally unramified. It proves that, for a
morphism locally of finite type, this open is compatible with arbitrary base change, in both
directions. All schemes lie in one universe `u`.

## Ring-theoretic part

- `mem_support_baseChange_iff`: let `M` be a finite module over a commutative ring `B` and
  `B → B'` an algebra. A prime `q` of `B'` lies in the support of `B' ⊗[B] M` if and only if
  its contraction to `B` lies in the support of `M`. The proof uses Mathlib's
  `Module.mem_support_iff_nontrivial_residueField_tensorProduct` on both sides, a Nakayama-type
  criterion. With `p` the contraction of `q`, two applications of
  `AlgebraTensorModule.cancelBaseChange` identify `κ(q) ⊗[B'] (B' ⊗[B] M)` with
  `κ(q) ⊗[κ(p)] (κ(p) ⊗[B] M)`, where `κ(p) → κ(q)` is
  `Ideal.ResidueField.map`. A field extension is faithfully flat, so the last module is
  nontrivial exactly when `κ(p) ⊗[B] M` is
  (`Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right`).
- `mem_unramifiedLocus_baseChange_iff`: let `A → B` be of finite type, and let `B'` be a pushout
  of `B` along `A → A'` (`Algebra.IsPushout A A' B B'`). A prime of `B'` lies in Mathlib's
  `Algebra.unramifiedLocus A' B'` if and only if its contraction to `B` lies in
  `Algebra.unramifiedLocus A B`. Mathlib's `Algebra.unramifiedLocus_eq_compl_support` writes
  both loci as complements of supports of Kähler differentials. Mathlib's
  `KaehlerDifferential.tensorKaehlerEquiv` identifies `Ω[B'⁄A']` with `B' ⊗[B] Ω[B⁄A]`,
  which is a finite `B'`-module since `A → B` is of finite type. The previous item then
  concludes.

## Scheme-theoretic part

For a morphism `f : X ⟶ Y`:

- `unramifiedLocus f : X.Opens` is the supremum of all opens `W` of `X` with
  `FormallyUnramified (W.ι ≫ f)`. `mem_unramifiedLocus_iff` and `le_unramifiedLocus` restate
  the definition. The instance `formallyUnramified_unramifiedLocus` says that `f` restricted to
  its unramified locus is formally unramified. The opens in the supremum cover the locus, and
  formal unramifiedness is local on the source (`IsZariskiLocalAtSource.of_iSup_eq_top`).
- `unramifiedLocus_comp_of_isOpenImmersion`: composing with an open immersion of the target
  does not change the locus. The two directions are Mathlib's `FormallyUnramified.of_comp` and
  the fact that open immersions are formally unramified.
- `unramifiedLocus_isOpenImmersion_comp`: for an open immersion `h : S ⟶ X`, the unramified
  locus of `h ≫ f` is the inverse image of that of `f`. One direction uses the images `h ''ᵁ W`
  and `Scheme.Hom.isoImage`. The other restricts `h` over an open of `X`
  (`morphismRestrict_ι`).
- `formallyUnramified_basicOpen_iff`, `mem_unramifiedLocus_of_mem_SpecMap` and
  `mem_unramifiedLocus_SpecMap_iff`: for a ring map `φ : A ⟶ B`, a basic open `D(b)` of
  `Spec B` is formally unramified over `Spec A` exactly when the localization `B_b` is a formally
  unramified `A`-algebra. This uses `basicOpenIsoSpecAway` and
  `HasRingHomProperty.Spec_iff`. Consequently every point of the unramified locus of
  `Spec.map φ` lies in `Algebra.unramifiedLocus A B`, by choosing a basic open inside a formally
  unramified neighbourhood and using `Algebra.basicOpen_subset_unramifiedLocus_iff`. For
  `φ` of finite type the converse holds by
  `Algebra.exists_formallyUnramified_of_isUnramifiedAt`.
- `mem_unramifiedLocus_iff_of_isAffine`: between affine schemes `S` and `T`, a point lies in
  the unramified locus of `k : S ⟶ T` if and only if its image under `S.isoSpec` lies in the
  unramified locus of `Spec.map k.appTop`. This writes `k` through the canonical isomorphisms
  with the spectra of global sections (`Scheme.isoSpec_hom_naturality`).
- `unramifiedLocus_of_isPullback`: for a pullback square `IsPullback fst snd f g` with `f`
  locally of finite type, `unramifiedLocus snd = fst ⁻¹ᵁ unramifiedLocus f`.
  - The inclusion `⊇` holds because formal unramifiedness is stable under base change, applied
    to the restriction of the square over the unramified locus of `f`
    (`isPullback_morphismRestrict`).
  - For `⊆`, let `x` be in the unramified locus of `snd`. Choose affine opens `U ∋ f (fst x)`,
    `V ∋ fst x` over `U`, and `U' ∋ snd x` over `U`. The pullback `P₀` of the restrictions
    `V → U ← U'` maps to the given pullback by `pullback.map`, an open immersion whose range
    contains `x` (`Scheme.Pullback.range_map`). Transporting along this map and the open
    immersion `U'.ι` puts a lift of `x` in the unramified locus of `P₀ → U'`. The affine
    description above makes its prime unramified over `Γ(U')`. Mathlib's
    `isPushout_appTop_of_isPullback` and `CommRingCat.isPushout_iff_isPushout` make
    `Γ(P₀)` a pushout of `Γ(V)` along `Γ(U) → Γ(U')`, and `Γ(V)` is of finite type over
    `Γ(U)`. The ring-theoretic base-change item then puts the contracted prime in the
    unramified locus of `Γ(U) → Γ(V)`. Reading this back through the affine description and
    the two open immersion lemmas puts `fst x` in the unramified locus of `f`.

Provenance: this is standard material on unramified morphisms. The unramified locus of a
morphism locally of finite type is the complement of the support of its relative
differentials, and the formation of relative differentials commutes with base change. The
Lean development is internal and uses the Mathlib results named above. It is used to produce
invariant open subschemes in the descent argument of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §6.5, proof of Theorem 1, printed p. 162 (module
`Langlands.GroupScheme.Descent.DvrAffinizationUnramifiedLocus`).
