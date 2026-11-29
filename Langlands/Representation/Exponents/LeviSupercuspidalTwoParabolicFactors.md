# Supercuspidal induction from a Levi with at most two parabolic ranges

This module proves, under explicit premises, the maximal-Levi step of
implication (i) ⇒ (iii) of Renard 2026, VI.5.4 Theorem (printed pp.174–175 / PDF
pp.180–181, source `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`). VI.5.3 (iii),
VI.5.3 (ii) and (i) ⇒ (ii) are hypotheses of its main theorem.

## The internal statement

`LeviSupercuspidalTwoParabolicFactorsStatement` has the binders of
`LeviSupercuspidalInductionAssociationStatement` for two actual rational parabolics
`P = MN` and `P' = MN'` with rational Levi maps from the same `M` and the same Levi
embedding `l' ≫ p' = l ≫ p`. The hypothesis for the maximal-Levi step requires every
actual parabolic `pR : R → G` with a rational Levi `lR : M → R` and `lR ≫ pR = l ≫ p`
to have the range of `p` or of `p'` as a subgroup functor. These two ranges may coincide.
For an irreducible `ρ` of `M(k)` whose normalized Jacquet modules vanish along every
proper actual parabolic of `M`, the conclusion is `HaveSameJordanHolderFactors` of
`i_P ρ` and `i_{P'} ρ`. The statement is
derived (internal): Renard states the case `l(M) = 2` for standard parabolics.

## Main theorem

`leviSupercuspidalTwoParabolicFactors_of_inputs hfilt hns hhom`, from
`LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v}` (VI.5.3 (iii)),
`LeviJacquetInductionNoSupercuspidalStatement.{u, v}` (VI.5.3 (ii)) and the internal
`LeviSupercuspidalAssociationHomStatement.{u, v}` ((i) ⇒ (ii)).

Proof. (i) ⇒ (ii) with the trivial association (`g = 1`, `φ = 𝟙`, `T = id`) gives nonzero
intertwiners `i_P ρ → i_{P'} ρ` and back. If `P'` is a `G(k)`-conjugate of `P`,
`exists_normalizing_conjugate` gives a conjugating point `n` normalizing `M`, and
`haveSameJordanHolderFactors_twoParabolic_of_conj` applies; otherwise
`haveSameJordanHolderFactors_twoParabolic_of_not_conj` applies. Both apply
`haveSameJordanHolderFactors_of_familyLength_le_two` (module
`ExactFamilyLengthTwoMatching`), i.e. the published `lengthTwoFactorMatchingCriterion`,
with Renard's counting function `l'(τ) = ∑ l(r_R τ)`:

- non-conjugate case: `R` runs over `P` and `P'` (the family `cond b r_P r_{P'}`);
- conjugate case: `R = P` only.

The hypotheses of the matching lemma are checked as follows.

1. *Exactness*: `leviJacquet_mapsShortExactIntertwiners` (published
   `leviParabolicFunctorsExact`).
2. *Detection*: `nontrivial_leviJacquet_of_twoParabolic` applies the published
   `exists_leviEmbedding_nontrivial_jacquet` (module `LeviSupercuspidalInductionDetection`,
   VI.2.1 and VI.5.3 (ii)) to an irreducible subquotient, gives a parabolic with Levi
   embedding `l ≫ p` along which it has a nonzero Jacquet module, and the two-parabolic
   hypothesis identifies its range with that of `P` or `P'`; nontriviality is transported
   by `nontrivial_leviJacquet_of_range_eq_comp_innerIso` at `g = 1`. In the conjugate
   case nontriviality along `P'` is transported to `P` through `P' = n P n⁻¹`.
3. *Total length at most two*: `exists_doubleCoset_conjugates` applies VI.5.3 (iii) to
   `r_R i_X ρ` for `X, R ∈ {P, P'}`. Its graded pieces are pullbacks of `ρ` along
   topological group isomorphisms, irreducible by the published
   `isIrreducible_comp_continuousMulEquiv_iff`, so `repLength` is the number `m` of
   double cosets (published `repLength_eq_of_hasSimpleFactors`). Each representative
   `z i` conjugates `R` to a parabolic with Levi embedding `l ≫ p`, hence to `P` or `P'`.
   Distinct indices give distinct conjugates: equal conjugates make `z j⁻¹ z i` normalize
   `R`, hence lie in `R(k)` (`mem_pointImage_of_range_comp_innerIso_eq`, from the
   published `parabolicSelfNormalizer`), so the double cosets coincide.
   `card_le_two_of_conjugates` and `card_add_le_two_of_conjugates` inject the indices
   into `Bool` (in the non-conjugate case conjugates of `P` and of `P'` never coincide).
4. *Count one*: an invariant subspace `S` of total length one carrying a nonzero value of
   the intertwiner. Frobenius reciprocity (published `leviFrobeniusReciprocity`, via
   `exists_leviJacquet_ne_zero_of_ne_zero` and `one_le_repLength_leviJacquet_of_ne_zero`)
   turns the inclusion of `S` and its composite with the intertwiner into nonzero maps out
   of Jacquet modules of `S`. In the non-conjugate case these force `r_P S ≠ 0` and
   `r_{P'} S ≠ 0`, total length at least two, a contradiction. In the conjugate case
   `i_{P'} ρ ≅ i_P (ρ ∘ ψ)` (`leviInductionIsoOfConj`, module `LeviInductionConjugation`,
   with `n` and `ψ⁻¹`, where `ψ` is
   the automorphism of `M` induced by `n`), the Jacquet module `r_P S` is irreducible with
   nonzero maps to `ρ` and to `ρ ∘ ψ`; Schur's lemma
   (`bijective_of_isIrreducible_of_ne_zero`, from Mathlib's `LinearMap.bijective_of_ne_zero`)
   gives `ρ ≅ ρ ∘ ψ` (`nonempty_equiv_of_repLength_leviJacquet_eq_one`), hence
   `i_P ρ ≅ i_{P'} ρ`.

## Group-scheme lemmas

- `range_iso_comp`, `range_comp_innerIso_comp_innerIso`, `range_comp_innerIso_mul_inv_eq`:
  ranges under precomposition with isomorphisms and iterated conjugation.
- `mem_pointImage_of_range_comp_innerIso_eq`: a rational point `g` with
  `range (q ≫ Int(g)) = range q` for an actual parabolic `q` lies in `q(k)`; it normalizes
  `range q` on every test scheme (published `comp_innerIso_hom`, and
  `comp_eq_constantPoint`, module `RepresentedSameLeviNormalizerProof`), and the published `parabolicSelfNormalizer` identifies this
  normalizer with `range q`.
- `exists_normalizing_conjugate`: if `range p' = range (p ≫ Int(g))` for parabolics with
  the same Levi embedding, there are `n ∈ G(k)` and `ψ : M ≅ M` with
  `ψ.hom ≫ l ≫ p = l ≫ p ≫ Int(n)` and `range p' = range (p ≫ Int(n))`. Uniqueness of
  representatives (published `SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`) gives
  `θ : P' ≅ P` with `θ.hom ≫ p = p' ≫ Int(g⁻¹)`; `l' ≫ θ.hom` is a second rational Levi of
  `P` (published `IsRationalLeviSubgroup.comp_iso`); the published
  `rationalLeviConjugacy` gives a radical point `u` and `ψ` with
  `l ≫ p ≫ Int(u) = ψ.hom ≫ l ≫ p ≫ Int(g⁻¹)` (through the published
  `comp_innerIso_hom_comp`); take `n = g u`.

## Other helpers

`subtype_ne_zero_of_exists` and `comp_ne_zero_of_injective` (nonvanishing of inclusions and
composites), `nontrivial_of_intertwiningMap_ne_zero`.

All universes, topologies and instances are those of the published represented
statements; field and carrier universes stay independent.
