# The Artin–Schreier sheaf under finite extension of the constant field

`Langlands.Henniart.Laumon.nonempty_upperStar_condensedArtinSchreierSheaf_iso Λ k k₁ χ` states

`Nonempty ((CondensedRing.upperStar Λ (AffineSpace.map PUnit (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))).obj (condensedArtinSchreierSheaf Λ k χ) ≅ condensedArtinSchreierSheaf Λ k₁ (χ.compAddMonoidHom (Algebra.trace k k₁).toAddMonoidHom))`.

Here `k ⊂ k₁` are finite fields (`[Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]`),
`Λ` is a commutative condensed ring object (`Sheaf (coherentTopology Profinite) Ab` with `MonObj`
and `IsCommMonObj`) in which `card k` and `card k₁` are invertible (`Invertible` instances in
`MonObj.Γ Λ`), and `χ : AddChar k (MonObj.Γ Λ)` is a character. The left side is the pullback,
along the base change morphism `𝔸¹_{k₁} → 𝔸¹_k` of the affine line, of weil-conjectures'
condensed Artin–Schreier sheaf `Lχ` on `𝔸¹_k`; the right side is the condensed Artin–Schreier
sheaf on `𝔸¹_{k₁}` of the character `χ ∘ Tr_{k₁/k}`.

Laumon's Frobenius trace formula (1987), (1.1.3.3), p. 139, composes the character with the
norm from `k₁` to `k`. For `J = 𝔾_a`, the norm is the field trace. The Lean proof constructs
the comparison of condensed character sheaves using a map of Lang covers.

## Notation and geometric lemmas

Write `q = card k`, `d = finrank k k₁`, so that `q₁ = card k₁ = q^d`
(`Module.card_eq_pow_finrank`).

- `add_pow_card_pow_of_ringHom`, `sum_pow_card_pow_of_ringHom`: in a commutative ring receiving a
  ring map from `k`, `x ↦ x^(q^i)` is additive (the ring has characteristic `p`, `q = p^n`).
- `traceSum_pow_card_sub`: for `T = ∑_{i<d} x^(q^i)`, `T^q − T = x^(q^d) − x` (telescoping sum).
- `traceSum_add`: `∑_{i<d} (x + y)^(q^i) = ∑_{i<d} x^(q^i) + ∑_{i<d} y^(q^i)`.
- `lineConstants k₁`: the ring map `k₁ → Γ(𝔸¹_{k₁}, ⊤)` of constants.
- `traceCoord k k₁ = ∑_{i<d} x^(q^i)`, a global function on `𝔸¹_{k₁}`, and `traceRoot k k₁`, the
  morphism `𝔸¹_{k₁} → 𝔸¹_k` over `Spec k₁ → Spec k` with this coordinate
  (`AffineSpace.homOfVector`); `traceRoot_appTop_coord` and `traceRoot_over` record its
  coordinate and its structure map, `traceRoot_appTop_constant` that it pulls a constant `t ∈ k`
  back to the constant `t ∈ k₁`.
- `traceRoot_comp_artinSchreierMap`: `traceRoot ≫ AS_k = AS_{k₁} ≫ (𝔸¹_{k₁} → 𝔸¹_k)`, where `AS_k`
  is the Artin–Schreier map `u ↦ u^q − u` of `𝔸¹_k` and `AS_{k₁}` is `x ↦ x^{q₁} − x` on
  `𝔸¹_{k₁}`. This is `traceSum_pow_card_sub`.
- `artinSchreierTranslation_comp_traceRoot`: translation by `a ∈ k₁` followed by `traceRoot` is
  `traceRoot` followed by translation by `Tr_{k₁/k}(a)`. This uses `traceSum_add` and Mathlib's
  `FiniteField.algebraMap_trace_eq_sum_pow`, `Tr(a) = ∑_{i<d} a^(q^i)`.

## Root maps and eigenmaps

The section `RootMaps` works with a commutative condensed ring object `Λ`, writes `reg Λ X` for the
regular module on a scheme `X`, and uses private declarations.

- `mapOver Λ f g t h : f_* reg ⟶ g_* reg` is pullback of regular sections along `t` with
  `t ≫ f = g`; `mapOver_comp`, `mapOver_congr`, `mapOver_push` and `mapOver_adjoint` give its
  functoriality and its adjoint description, and `pull_eq_mapOver` identifies it with
  weil-conjectures' `condensedPull`.
- `rootMap Λ π v q r h i : v^* L ⟶ π_* reg` is defined for a morphism `i : L ⟶ q_* reg`, a cover
  `π : Y → X`, a morphism `v : X → A`, and a root `r : Y → A` with `r ≫ q = π ≫ v`. It is `v^*`
  of `i`, followed by pullback of sections along `r`, and then the counit of `v^* ⊣ v_*`.
  `rootMap_adjoint` and `rootTrivialization_eq` show that its adjoint `π^* v^* L ⟶ reg` is the
  composite `π^* v^* L ≅ r^* q^* L ⟶ r^* reg ≅ reg`. So it is an isomorphism when
  `q^* L ⟶ reg` is (`rootMap_adjoint_iso`).
- `rootMap_comp`: if `τ` is a deck transformation of `π`, `σ` one of `q`, `τ ≫ r = r ≫ σ` and
  `i` is an eigenvector of `σ` with eigenvalue `c`, then `rootMap` is an eigenvector of `τ`
  with eigenvalue `c`.
- `translation_mapOver` (through `deck_chain_mapOver`) identifies weil-conjectures' translation
  action `condensedArtinSchreierTranslationAction Λ k a` on `AS_{k*} reg` with `mapOver` along
  the translation by `a`. `translation_add` shows that these maps compose additively, and
  `image_eigen` shows that the inclusion `asInclusion Λ k ψ` of `Lψ` (the image of the
  character projector `condensedArtinSchreierProjector Λ k ψ`) is an eigenvector of translation
  by `b` with eigenvalue `ψ(b)`. The projector is written as the character average by
  `condensedArtinSchreierProjector_eq_sum`, and `sum_eigen` reindexes that average.
- `asInclusion_evaluation` is weil-conjectures' `condensedArtinSchreierProjector_evaluation`: the
  adjoint `AS^* Lψ ⟶ reg` of the inclusion is an isomorphism. With `rootMap_adjoint_iso` this
  gives `asRootMap_isIso`, and with `rootMap_comp` and `image_eigen` it gives `asRootMap_comp`.
- `eigenmap_of_smul` packages these two properties as weil-conjectures' `CondensedEigenmap`.

## The trace comparison

Let `Y = coverY k₁` be the Artin–Schreier cover `AS_{k₁} : 𝔸¹_{k₁} → 𝔸¹_{k₁}` as an object over
`𝔸¹_{k₁}`. `coverAction k₁` is the action of `k₁` on `Y` by the translations `x ↦ x + a`.
`coverAction_transitive` says that it is transitive on geometric points of the fibres (from
weil-conjectures' `Etale.exists_eq_comp_artinSchreierTranslation`).

- `pulled_eigenmap`: the root map of `Lχ` along `v = (𝔸¹_{k₁} → 𝔸¹_k)`, `q = AS_k` and the root
  `traceRoot` is an eigenmap of character `χ ∘ Tr_{k₁/k}` for this action. Its root relation is
  `traceRoot_comp_artinSchreierMap`, and its eigenrelation is
  `artinSchreierTranslation_comp_traceRoot` combined with `asRootMap_comp`.
- `identity_eigenmap`: the root map of `L(χ₁)`, `χ₁ : k₁ → Γ(Λ)`, along `v = 𝟙`, `q = AS_{k₁}` and
  the root `𝟙` is an eigenmap of character `χ₁`. Its root relation is
  `id_comp_artinSchreierMap_cover`.

Proof of `nonempty_upperStar_condensedArtinSchreierSheaf_iso`:
`AffineSpace.finiteField_artinSchreier_map k₁` shows that `Y → 𝔸¹_{k₁}` is finite, étale and
surjective. Weil-conjectures' isotypic recognition `condensed_isotypic_recognition` applies to
both eigenmaps, with the same character `χ ∘ Tr` (for `identity_eigenmap`, `χ₁ = χ ∘ Tr`). Each
eigenmap, followed by the projection onto the image of the character projector of the cover,
becomes an isomorphism on a pro-étale cover. `condensedArtinSchreier_tensor_add_of_local_map`
then gives isomorphisms `e₁ : v^* Lχ ≅ image` and `e₂ : 𝟙^* L(χ ∘ Tr) ≅ image`. The result is
`e₁ ≪≫ e₂.symm ≪≫ (CondensedRing.upperStarId Λ _).app _`.

## Elaboration notes

The module sets the options with which weil-conjectures is compiled
(`backward.isDefEq.respectTransparency false`, `maxSynthPendingDepth 3`) together with
`synthInstance.maxSize 2048` and `maxRecDepth 4096`. It marks `CondensedRing.upperStar`, its
comparisons and its adjunction as locally irreducible in `RootMaps`, as the source file does.

## Provenance

The section `RootMaps` is adapted from weil-conjectures (commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), file
`WeilConjectures/AlgebraicGeometry/ArtinSchreierTrace/CondensedArtinSchreierTensorEigenmaps.lean`,
SHA-256 `a7ea7e4d3bab92e390cba2268338da3ecaf43bd525d7836acedce5a77e675dcf`,
Copyright (c) 2026 Bin Wu, Apache License 2.0 (`licenses/WeilConjectures/LICENSE`). The
modification notice is in the header of the Lean file. The source uses these declarations for
the product torsor over `𝔸¹_k × 𝔸¹_k` and declares them private, so they are not available by
import. The geometric lemmas, `coverAction`, the two eigenmaps and the main theorem are new.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, Exemple (1.1.3),
  (1.1.3.3), printed p. 139. SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.

## Axioms

`#print axioms` for `nonempty_upperStar_condensedArtinSchreierSheaf_iso`, checked in the pinned
environment, lists only `propext`, `Classical.choice` and `Quot.sound`.
