# Nonvanishing of the descended continued weak-expansion factors

In the proof of Waldspurger's Proposition V.1.1, assertion (1), the map `v ↦ v_s` at a Weyl
index `s` descends to the weak Jacquet module along the outer parabolic `P'`, and it is
nonzero. See J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d’après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), printed p. 289 (PDF p. 55). Waldspurger takes
the nonvanishing from Proposition IV.2.2. This module proves it for the factors of the module
`RationalWeakContinuedFactorJacquet`. The proof is different: at a regular parameter the
continued standard operator is nonzero, and the remaining steps of the construction lose
nothing.

## Statement

`CFactorContinuedNonvanishingStatement` takes the data of `cFactorContinuedJacquetHom` up to the
representation `B` of the standard Levi. It states the following. Suppose the carrier of `B` is
nontrivial. Let `p` be a continued pair of the auxiliary standard intertwiner for the conjugate
of `B`, and let `z` be an unramified character whose transported parameter lies in
`p.regularRegion`. Then `cFactorContinuedJacquetHom` at `z` is a nonzero intertwiner, and
`cFactorOfMap` of the continued intertwiner `cFactorContinuedIntertwiner` at `z` is a nonzero
linear map. The theorem `cFactorContinuedNonvanishing` proves it from the two theorems below.

## Generic lemmas

- `intertwiningMap_comp_ne_zero_of_injective`: an injective intertwiner composed after a
  nonzero intertwiner gives a nonzero intertwiner.
- `intertwiningMap_comp_ne_zero_of_surjective`: a nonzero intertwiner composed after a
  surjective intertwiner gives a nonzero intertwiner.
- `equiv_conj_ne_zero`: for equivalences of representations `e₀`, `e₁` and a nonzero
  intertwiner `J`, the composite `e₁⁻¹ ∘ J ∘ e₀` is nonzero.
- `staged_comp_ne_zero`: `S ∘ o⁻¹ ∘ J ∘ a ∘ t` is nonzero for equivalences `t`, `a`, `o`, a
  nonzero `J` and an injective `S`. This is the shape of `cFactorStagedIntertwinerOfMap`.
- `exists_ne_zero_of_descent`: let `JH x ≠ 0` for some `x`, let `q` be surjective, let `E` be
  injective with `E 0 = 0`, and let `E (JH (q v)) = f v` for all `v`. Then `f v ≠ 0` for some
  `v`.
- `smoothRep_hom_iso_injective`: the underlying map of an isomorphism of smooth representations
  is injective.
- `Langlands.Classification.LeftCuspidalDerivative.nontrivial_of_isIrreducible`: an irreducible smooth representation has a
  nontrivial carrier. It is a simple module over the group algebra.
- `nontrivial_contragredient`: suppose compact open subgroups are cofinal among the open
  subgroups (`CompactOpenCofinal`). Then the smooth contragredient of a smooth representation
  with nontrivial carrier has a nontrivial carrier. A nonzero vector has a smooth functional
  that does not vanish on it (`CompactSplitting.exists_smooth_functional_ne_zero`).
- `firstAdjointness_forward_ne_zero`: normalized first adjointness
  (`FirstAdjointness.forward`) sends a nonzero intertwiner into a normalized induced
  representation to a nonzero intertwiner on the Jacquet module. `FirstAdjointness.forward` is
  the underlying map of the linear equivalence `FirstAdjointness.equiv`.

## Descent of a nonzero auxiliary intertwiner

Fix `B` and an intertwiner `J` between the two auxiliary Levi-normalized inductions of the
conjugate of `B`. Suppose `J ≠ 0`.

- `cFactorStagedIntertwinerOfMap_ne_zero`: the staged intertwiner is nonzero. It is the
  normalizer translation, the input normalization, `J`, the inverse output normalization and
  induction in stages. The first three of the other maps are equivalences. Induction in stages
  is the underlying map of an isomorphism of smooth representations, so it is injective.
- `cFactorJacquetHomOfMap_ne_zero`: its descent to the ordinary normalized Jacquet module along
  the outer parabolic is nonzero, by `firstAdjointness_forward_ne_zero`.
- `exists_cFactorOfMap_ne_zero` and `cFactorOfMap_ne_zero`: the map `cFactorOfMap` on vectors
  has a nonzero value, so it is a nonzero linear map. The descended map has a nonzero value on
  some Jacquet class, and the Jacquet quotient map is surjective. By `cFactorJacquetHomOfMap_mk`,
  the stage-change equivalence carries the value on the class of `v` to `cFactorOfMap` at `v`.

## Continued factors

Let `p` be a `ContinuedPair` for the conjugate of `B`, and let `z` be an unramified character
whose transported parameter lies in `p.regularRegion`. Assume that the carrier of `B` is
nontrivial.

- `cFactorContinuedIntertwiner_ne_zero`: the continued auxiliary intertwiner
  `cFactorContinuedIntertwiner` is nonzero. It conjugates `ContinuedPair.operator` at the
  regular parameter by the twist congruences `e₀`, `e₁`. That operator is nonzero by
  `continuedPair_operator_ne_zero`. The conjugate of `B` has the same carrier as `B`.
- `cFactorContinuedJacquetHom_ne_zero`: the continued factor on the ordinary normalized Jacquet
  module, `cFactorContinuedJacquetHom`, is nonzero.
- `exists_cFactorOfMap_continued_ne_zero` and `cFactorOfMap_continued_ne_zero`: the continued
  factor on vectors of the twisted source induced representation has a nonzero value, and it is
  a nonzero linear map.

The lemma `continuedPair_operator_ne_zero` (module `ActualCommonLeviNonvanishing`) follows
Waldspurger, IV.1 (10), printed p. 283, through a compact test vector. The hypothesis
on `B` holds for an irreducible representation by `Langlands.Classification.LeftCuspidalDerivative.nontrivial_of_isIrreducible`. For
the smooth contragredient of such a representation it holds by `nontrivial_contragredient`,
given cofinality of compact open subgroups.
