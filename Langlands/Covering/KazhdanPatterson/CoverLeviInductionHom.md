# Intertwiners between inductions of cuspidal representations of covered standard Levis

Module `Langlands.Covering.KazhdanPatterson.CoverLeviInductionHom`, namespace
`Langlands.KazhdanPatterson`.

## Setting

Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`). Throughout, `σ` is a
central two-cocycle on `GL_r(F)` with values in the `n`-th roots of unity,
`D : LocalSplitData (projection σ)` is an open local splitting of its extension `G̃ = σ.Extension`,
which carries the topology `D.topology`, and `(n : F) ≠ 0`. Representations have complex
scalars. For sets `I ⊆ K` of simple roots, `M̃_I = kpStandardLevi σ I` and
`M̃_K = kpStandardLevi σ K` are the covered standard Levis, `i^K_I = kpLeviInduction σ D hn hIK`
is normalized parabolic induction from `M̃_I` to `M̃_K`, and `r^K_I = kpLeviJacquet σ D hn hIK`
is the normalized Jacquet functor. Cuspidality is `IsKPStandardCuspidal`. For `g ∈ G̃` with
`x ∈ M̃_I ↔ g⁻¹ x g ∈ M̃_I`, the conjugate `ᵍρ = (conjugationFunctor g hg).obj ρ` is
`x ↦ ρ(g⁻¹ x g)`. `HomSpace.length` is the module length of a space of intertwiners.

## Declarations

- `intertwiningMapCompSymmEquiv e ρ τ`: for a group isomorphism `e : H ≃* G`, intertwiners
  `ρ → τ ∘ e` are the intertwiners `ρ ∘ e⁻¹ → τ`, with the same underlying linear maps.
- `kpLevi_length_hom_le_one`: Schur's lemma on `M̃_I`. For smooth irreducible
  representations `A, B` of `M̃_I`, `HomSpace.length A B ≤ 1`.
- `length_hom_eq_zero_of_subsingleton`: intertwiners out of a zero representation form a
  space of length zero.
- `kpLeviInductionHomEquiv hIK Y ρ`: Frobenius reciprocity
  `Hom_{M̃_K}(Y, i^K_I ρ) ≃ Hom_{M̃_I}(r^K_I Y, ρ)` as a complex linear equivalence.
- `exists_kpLeviInduction_jacquet_filtration`: let `ρ, ρ'` be irreducible representations of
  `M̃_I` with `ρ'` cuspidal. Then `r^K_I i^K_I ρ'` has a finite filtration `s` with a set
  `full` of indices and elements `g j` such that every graded piece has intertwiners to `ρ` of
  length at most one; a piece with nonzero intertwiners to `ρ` is a full piece, with
  `g j ∈ M̃_K` normalizing `M̃_I` and `ᵍʲρ' ≅ ρ`; and distinct full pieces have `g j` in
  distinct cosets `g j M̃_I`.
- `exists_conjugate_iso_of_kpLeviInduction_hom_ne_zero`: for irreducible `ρ, ρ'` on `M̃_I`
  with `ρ'` cuspidal, a nonzero intertwiner `i^K_I ρ' → i^K_I ρ` gives `g ∈ M̃_K`
  normalizing `M̃_I` with `ᵍρ' ≅ ρ`.
- `kpLeviInduction_endomorphism_eq_smul_id`: let `ρ` be irreducible and cuspidal on `M̃_I`.
  If every `g ∈ M̃_K` that normalizes `M̃_I` and has `ᵍρ ≅ ρ` lies in `M̃_I`, then every
  endomorphism of `i^K_I ρ` is a scalar multiple of the identity.

## Proofs

Schur's lemma: `G̃` is second countable (`localSplit_secondCountableTopology`), hence so is
`M̃_I`. `Schur.separableSmooth_scalarEndomorphism` makes every endomorphism of a smooth
irreducible representation of `M̃_I` scalar, and `Schur.length_hom_le_one_of_scalar` turns this
into the length bound.

Frobenius reciprocity: `i^K_I` is the pullback along the isomorphism
`e : M̃_I ∩ M̃_K ≅ M̃_I` (`Aubert.General.subgroupOfContinuousEquiv`) followed by normalized
induction for the semidirect decomposition `kpStandard_isSemidirectDecomposition_of_subset`,
and `r^K_I` is the normalized Jacquet functor followed by the inverse pullback. The unipotent
radical inside `M̃_K` is closed and a limit of compact subgroups
(`kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups`), so
`Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups` gives the modulus identity.
`Aubert.General.FirstAdjointness.equiv` is then the adjunction for the decomposition, and
`intertwiningMapCompSymmEquiv` moves the pullback to the other side.

The filtration: the published geometric lemma `kpLeviCuspidalGeometricLemma`, applied with
`J = I`, filters `r^K_I i^K_I ρ'`. Its full pieces are isomorphic to conjugates `ᵍʲρ'` with
`g j ∈ M̃_K` normalizing `M̃_I`. Every other piece is zero, because the alternative there is
an induction from `M̃_{J'}` with `J' ⊂ I` and `|J'| = |I|`, which is impossible. On a full piece
the conjugate `ᵍʲρ'` is irreducible (`isIrreducible_conjugationFunctor_obj_iff`), so Schur's
lemma bounds the length by one, and `Schur.length_hom_eq_zero_of_not_equiv` gives length zero
unless `ᵍʲρ' ≅ ρ`. On a zero piece the length is zero.

Nonzero intertwiner: Frobenius reciprocity carries `f ≠ 0` to a nonzero intertwiner
`r^K_I i^K_I ρ' → ρ`. `HomSpace.length_le_sum` bounds its length by the sum over the graded
pieces. If no full piece had `ᵍʲρ' ≅ ρ`, every term would vanish, and the space would be
zero.

Endomorphisms: the full pieces with `g j ∈ M̃_I` are at most one, because their `g j` lie in
distinct cosets of `M̃_I`. By hypothesis every other piece has no intertwiners to `ρ`.
`HomSpace.length_le_of_single_piece` gives length at most one for
`Hom(r^K_I i^K_I ρ, ρ)`, hence, by Frobenius reciprocity, for `End(i^K_I ρ)`.
`HomSpace.exists_smul_eq_of_length_le_one` then writes every endomorphism as a multiple of the
identity; if the identity is zero, the representation is zero and the multiple `0` works.

## Sources

This is the covered-Levi form of the computation of intertwiners in the proof of Renard,
*Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Théorème
VII.1.3, equation (VII.1.3.1), printed p. 225: by adjunction,
`Hom_G(π, π') ≃ Hom_{M'}(r_{P'} i_P ρ, ρ')`, and the geometric lemma describes the source. The
dimension bound `dim Hom_G(i_P ρ, i_{P'} ρ') ≤ |W_M \ W(ρ, ρ')|` of Théorème VI.5.4, printed
pp. 173–174, is proved there in the same way from Proposition VI.5.3 (iii), printed p. 173. The
adjunction is Proposition VI.1.2, printed p. 136, and Schur's lemma is Proposition III.1.8,
printed p. 62. The geometric lemma is VI.5.1, beginning on printed p. 161; on the covered Levis of a
cover of `GL_r(F)` it is the published theorem `kpLeviCuspidalGeometricLemma`. Kaplan, Lapid
and Zou, *Classification of irreducible representations of metaplectic covers of the general
linear group over a non-archimedean local field*, Proposition 6.10(1), printed p. 1081, apply
Renard's VII.1.3 to these covers.
