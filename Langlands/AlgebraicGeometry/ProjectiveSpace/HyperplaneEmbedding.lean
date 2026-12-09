import Langlands.AlgebraicGeometry.ProjectiveSpace.CoordinateEmbedding
import Langlands.AlgebraicGeometry.ProjectiveSpace.HyperplaneGradedQuotient

/-! # The polynomial-Proj embedding of a hyperplane -/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace Langlands.AlgebraicGeometry.ProjectiveSpace

universe u

variable {K : Type u} [Field K] {n : ℕ}

section Embedding

variable (c : Fin (n + 2) → K) (k : Fin (n + 2))

local notation "ψ" => hyperplaneGradedRestriction c k

/-- The projective morphism induced by eliminating coordinate `k` from the hyperplane equation. -/
def hyperplaneEmbedding : ProjectiveSpace K n ⟶ ProjectiveSpace K (n + 1) :=
  Proj.map ψ (irrelevant_le_map_of_surjective ψ (hyperplaneGradedRestriction_surjectiveInDegree c k))

instance isClosedImmersion_hyperplaneEmbedding : IsClosedImmersion (hyperplaneEmbedding c k) :=
  isClosedImmersion_map_of_surjective ψ (hyperplaneGradedRestriction_surjectiveInDegree c k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The hyperplane embedding preserves the structure morphism to the field. -/
@[reassoc]
theorem hyperplaneEmbedding_toSpec :
    hyperplaneEmbedding c k ≫ projectiveSpaceToSpec K (n + 1) = projectiveSpaceToSpec K n := by
  refine (Proj.mapAffineOpenCover ψ (irrelevant_le_map_of_surjective ψ
    (hyperplaneGradedRestriction_surjectiveInDegree c k))).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    hyperplaneEmbedding, projectiveSpaceToSpec, Proj.awayι_comp_map_assoc ψ _ s.1.2 _ s.2.2,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  ext r
  simp [Away.map, HomogeneousLocalization.map_mk, fromZeroRingHom,
    hyperplaneGradedRestriction, hyperplaneRestriction, projectiveSpaceConstants]

/-- The graded substitution is also surjective on the whole polynomial ring. -/
theorem hyperplaneGradedRestriction_surjective : Function.Surjective ψ := by
  intro p
  refine ⟨rename k.succAbove p, ?_⟩
  have he : (hyperplaneRestriction c k).comp (rename k.succAbove) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  exact DFunLike.congr_fun he p

/-- The image consists of the homogeneous primes containing the defining linear form. -/
theorem range_hyperplaneEmbedding (hk : c k ≠ 0) :
    Set.range (hyperplaneEmbedding c k : ProjectiveSpace K n → ProjectiveSpace K (n + 1)) =
      ProjectiveSpectrum.zeroLocus (projectiveSpaceGrading K (n + 1))
        {(hyperplaneEquation c : ProjectiveCoordinateRing K (n + 1))} := by
  ext x
  let p : ProjectiveSpectrum (projectiveSpaceGrading K (n + 1)) := x
  change (∃ y, hyperplaneEmbedding c k y = x) ↔
    p ∈ ProjectiveSpectrum.zeroLocus (projectiveSpaceGrading K (n + 1))
      {(hyperplaneEquation c : ProjectiveCoordinateRing K (n + 1))}
  simp only [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  constructor
  · rintro ⟨y, rfl⟩
    have he : (hyperplaneEquation c : ProjectiveCoordinateRing K (n + 1)) ∈
        RingHom.ker (ψ).toRingHom := by
      rw [hyperplaneGradedRestriction_ker c k hk]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hy : ψ (hyperplaneEquation c) = 0 := he
    change ψ (hyperplaneEquation c) ∈ (show ProjectiveSpectrum _ from y).asHomogeneousIdeal
    rw [hy]
    exact zero_mem _
  · intro hp
    have hsurj : Function.Surjective (ψ).toRingHom := hyperplaneGradedRestriction_surjective c k
    have hker : RingHom.ker (ψ).toRingHom ≤ p.asHomogeneousIdeal.toIdeal := by
      rw [hyperplaneGradedRestriction_ker c k hk, Ideal.span_singleton_le_iff_mem]
      exact hp
    let q := p.asHomogeneousIdeal.map ψ
    have hq : q.comap ψ = p.asHomogeneousIdeal := by
      apply HomogeneousIdeal.ext
      change Ideal.comap (ψ).toRingHom (Ideal.map (ψ).toRingHom p.asHomogeneousIdeal.toIdeal) = _
      rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
    have hprime : q.toIdeal.IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
    have hirrelevant : ¬ HomogeneousIdeal.irrelevant (projectiveSpaceGrading K n) ≤ q := by
      intro h
      apply p.not_irrelevant_le
      rw [← hq]
      apply (HomogeneousIdeal.irrelevant_le _).mpr
      intro d hd a ha
      exact h (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ((ψ).map_mem ha))
    refine ⟨(⟨q, hprime, hirrelevant⟩ : ProjectiveSpectrum _), ?_⟩
    exact ProjectiveSpectrum.ext hq

end Embedding

/-- A nonzero hyperplane equation gives a closed projective embedding over the field with
image its projective vanishing locus. -/
def ProjectiveHyperplaneEmbeddingStatement : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (c : Fin (n + 2) → K) (k : Fin (n + 2)),
    c k ≠ 0 →
      IsClosedImmersion (hyperplaneEmbedding c k) ∧
      hyperplaneEmbedding c k ≫ projectiveSpaceToSpec K (n + 1) = projectiveSpaceToSpec K n ∧
      Set.range (hyperplaneEmbedding c k : ProjectiveSpace K n → ProjectiveSpace K (n + 1)) =
        ProjectiveSpectrum.zeroLocus (projectiveSpaceGrading K (n + 1))
          {(hyperplaneEquation c : ProjectiveCoordinateRing K (n + 1))}

theorem projectiveHyperplaneEmbedding : ProjectiveHyperplaneEmbeddingStatement.{u} :=
  fun _ _ _ c k hk => ⟨inferInstance, hyperplaneEmbedding_toSpec c k,
    range_hyperplaneEmbedding c k hk⟩

end Langlands.AlgebraicGeometry.ProjectiveSpace
