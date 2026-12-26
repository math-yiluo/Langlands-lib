# Conjugations of a pinned dual group that preserve its splitting (proof)

Module `Langlands.Endoscopy.Cover.PinnedDualGroupConjugationProof`, namespace
`Langlands.Endoscopy.Cover.PinnedDualGroup`. The theorem

```lean
theorem pinnedConjugation : PinnedConjugationStatement.{u, v, w}
```

proves `Langlands.Endoscopy.Cover.PinnedDualGroup.PinnedConjugationStatement` (module
`Langlands.Endoscopy.Cover.PinnedDualGroupConjugation`). Its Markdown page states the result:
conjugation by the `GL_n`-component `g` of `(g, w) ∈ L.group` is the matrix form of a pinned
automorphism of the pinned dual group `D`, if it acts on `j(T̂)` through the Galois action of
`w` up to a Weyl element `ω` and permutes the simple root homomorphisms `x_i`. The proof below
takes the Weyl element of the conclusion to be the `ω` of the hypothesis.

Notation: `j = D.torusEmbedding`, `x_i = D.rootEmbedding i`, `ρ(σ) = torusAction F K T σ` on
`Y = X_*(T_K)`, `(ω⁻¹)^∨` the coweight map of `ω⁻¹`, and `datum = D.datum.weightMap`, the
identification of `X^*(T̂)` with `Y`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6 (Γ-splittings of `Ĝ` and the action of the L-group on them). The Lean proof follows
the outline in the section "Why it holds" on the statement's page, with two differences. In the
torus step the torus automorphism is built from a lattice automorphism, not by restricting `θ`,
and the square is then checked on complex points (step 3 below). In the simple-root step, the
fact that `θ` maps simple roots to simple roots is not deduced from the action of `T̂` on root
groups: it comes from comparing coroots at the level of matrices, through the identity
`j(t) x_i(c) j(t)⁻¹ = x_i(t(i^∨) c)` (step 5 below).

## The proof in Lean

### 1. Conjugation preserves the dual group

* `glPoint g` is the complex point of `GL_n` with matrix `g`, and `glPoint_ext` says that complex
  points of `GL_n` are determined by their matrices.
* `conjRep g` is `D.rep` followed by the inner automorphism `GroupScheme.innerIso (glPoint g)` of
  `GL_n`. `conjRep_rationalMatrix` computes its matrices: `g * D.matrix x * g⁻¹`.
* `conj_mem_dual` and `conj_inv_mem_dual`: conjugating `(h, 1)` by `(g, w)` in the subgroup
  `L.group` of `GL_n(ℂ) × W` gives `(g h g⁻¹, 1)`, so conjugation by `g` and by `g⁻¹` preserves
  `L.dual`.

### 2. Conjugation is an automorphism of `D.group`

* `range_conjRep`: `conjRep g` and `D.rep` have the same image subgroup functor. Both inclusions
  come from `SubgroupFunctor.range_le_of_dense_rationalPoints`: `D.group` is smooth over `ℂ`
  (it is connected reductive), hence reduced
  (`SmoothReducedProof.isReduced_of_smooth_over_field`) with dense complex points
  (`PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed`); both maps are closed
  subgroups (`D.isClosedSubgroup` and `IsClosedSubgroup.comp_iso`); and on complex points the
  inclusions follow from `D.dual_eq` and step 1.
* `exists_conjIso`: `IsClosedSubgroup.sourceIsoOfRangeEq` and
  `IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp` give `θ : D.group ≅ D.group` with
  `θ ≫ D.rep = conjRep g`, so `D.matrix (θ x) = g D.matrix(x) g⁻¹`
  (`MatrixRepresentation.rationalMatrix_restrict`).

### 3. The torus automorphism

* `latAut σ ω : Y ≃+ Y` is `y ↦ ρ(σ)((ω⁻¹)^∨ y)` (`latAut_apply`), and `charAut σ ω` is the
  automorphism of `X^*(T̂)` that corresponds to it under `datum` (`weightMap_charAut`).
* `θ_T := IsSplitTorus.isoOfCharacterEquiv` applied to `(charAut (q w)⁻¹ ω).symm`. By
  `IsSplitTorus.character_congr_isoOfCharacterEquiv` it satisfies
  `datum (χ ∘ θ_T) = ρ(q w)⁻¹ ((ω⁻¹)^∨ (datum χ))`, the character identity of the conclusion.
* `torus_square` proves the field `square`, `inclusion ≫ θ = θ_T ≫ inclusion`. Two morphisms
  from a smooth `ℂ`-scheme to a separated one are equal if they agree on complex points
  (`overHom_ext_of_rationalPoints`, from `PointTopology.hom_ext_of_denseRationalPoints`), and `T̂`
  is smooth. Every complex point of `T̂` is `torusPoint t` (`torusPoint_surjective`).
  `torusPoint_eq_of_characterValues` (from `characterValues_torusPoint`) and
  `characterValues_map_groupHom` give
  `θ_T(torusPoint t) = torusPoint (weylOnDual P ω⁻¹ (t ∘ ρ(q w)⁻¹))`. Then
  `D.matrix_injective`, `exists_conjIso` and hypothesis 1 show that both sides have the same
  matrix.

### 4. Roots and coroots

`IsRootDatumOf.torusTransport`, applied to `θ_T`, `θ` and `torus_square`, transports the root
datum of `(D.group, T̂)` along the pair `(θ_T, θ)`. `IsRootDatumOf.rootIndexEquiv` then gives the
permutation `τ` of root indices
with `rootIndexEquiv_root` and `rootIndexEquiv_coroot`. The Weyl image of `T̂` is finite
(`splitTorusWeylImageFinite`). This gives `indexEquiv`, `root_eq` and `coroot_eq`.

### 5. Simple roots

* `coroot_eq_latAut`: if `g x_i(c) g⁻¹ = x_{i'}(c)` for all `c`, then `i^∨ = latAut (q w)⁻¹ ω
  (i'^∨)`. Conjugate `j(t) x_i(1) j(t)⁻¹ = x_i(t(i^∨))` (`D.isDualRootHom`) by `g`, and use
  hypothesis 1 and the injectivity of `x_{i'}` (`D.rootEmbedding_injective`). This gives
  `t(i^∨) = t(latAut (i'^∨))` for every `t : Hom(Y, ℂ^×)`. Such homomorphisms separate the
  points of `Y` (`eq_of_forall_unitsHom`): if `y₁ ≠ y₂`, the perfect pairing `P.toLinearMap`
  gives `x` with `⟨x, y₁ - y₂⟩ ≠ 0`, and `t = 2^{⟨x, ·⟩}` separates `y₁` from `y₂`.
* `indexEquiv_eq_of_coroot`: by `D.datum.root_weightMap` and the character identity of `θ_T`,
  the root `τ(a)` has datum index `i'`. With `D.mem_base_iff` this shows that `τ` maps the simple
  roots into the simple roots. `mem_iff_of_mapsTo` (a permutation that maps a finite set into
  itself maps it onto itself) gives `simple_iff`.

### 6. Root vectors

* `rootEmbedding_indexEquiv`: the simple root homomorphism `x_{datum a}` is
  `D.matrix ∘ D.simpleRootPoint a`, the matrix form of the normalized parametrization of `a`.
* `rootVector_of_conj`: let `x_a` and `x_{a'}` be the normalized parametrizations of the simple
  roots `a` and `a' = τ(a)`. First `x_a ≫ θ = x_{a'}`, by agreement on complex points of the
  vector group, which is smooth (`Corepresented.smooth_groupScheme_iff`), and by comparing
  matrices with hypothesis 2. Then the field `derivative` of the parametrizations and
  `Lie.targetMapLinear_comp` give `dθ(X_a) = X_{a'}` (`rootVector_eq`).

The theorem `pinnedConjugation` collects steps 2–6 into the pinned isomorphism
`D.pinning.Iso D.pinning`, with the matrix identity of step 2 and the character identity of
step 3.
