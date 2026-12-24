import Langlands.Stabilization.Elliptic.AdelicTorusProjection
import Langlands.GaloisCohomology.Global.BrauerSequence.FiniteComparison
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.RealComponents
import Langlands.ClassFieldTheory.Global.IdeleTotalSection
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof

/-! Coordinates on the idèles specified by a system of place embeddings. -/

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField.LiesOver

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global Global.AdelicFunctoriality Galois GaloisCohomology ClassFieldTheory.Global
open scoped Global.AdelicFunctoriality.FiniteExtension
open InfinitePlace.Completion

variable {F : Type} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (E : IntermediateField F (AlgebraicClosure F))
  [NumberField E]

theorem projectUnit_finite (v : HeightOneSpectrum (𝓞 F)) (u : Ideles E) :
    (projectUnit F E _ (adeleFiniteEvaluation F v) (ι.finite v) u).val =
      completionEmbeddingOfAlgHom (placeEmbedding ι E v) (u.val.2 (localPlace ι E v)) := by
  let ψ := (completionEmbeddingOfAlgHom (placeEmbedding ι E v)).toRingHom.comp
    (adeleFiniteEvaluation E (localPlace ι E v)).toRingHom
  refine projectUnit_val F E _ _ _ ψ (completionEmbeddingOfAlgHom_algebraMap _) ?_ u
  intro b
  let q := localPlace ι E v
  change completionEmbeddingOfAlgHom (placeEmbedding ι E v)
    (FiniteExtension.completionMap (q.under (𝓞 F)) q (b.2 (q.under (𝓞 F)))) = _
  rw [completionMap_under_eq v q b.2]
  exact (completionEmbeddingOfAlgHom (placeEmbedding ι E v)).commutes (b.2 v)

private theorem realCompletionToClosure_base (w : NumberField.InfinitePlace F) (a : w.Completion) :
    realCompletionToClosure ι E w (NumberField.LiesOver.completionMap w (realPlace ι E w) a) =
      algebraMap w.Completion (AlgebraicClosure w.Completion) a := by
  apply (closureToComplex w).injective
  rw [closureToComplex_realCompletionToClosure, closureToComplex_algebraMap]
  refine infinitePlaceCompletion_ext (v := w)
    ((continuous_realCompletionToComplex ι E w).comp
      (NumberField.LiesOver.continuous_completionMap (v := w) (w := realPlace ι E w)))
    (isometry_extensionEmbedding w).continuous ?_ a
  intro b
  change realCompletionToComplex ι E w
      (NumberField.LiesOver.completionMap w (realPlace ι E w) (algebraMap F _ b)) =
    extensionEmbedding w (algebraMap F _ b)
  have hbase : NumberField.LiesOver.completionMap w (realPlace ι E w) (algebraMap F _ b) =
      algebraMap E _ (algebraMap F E b) :=
    NumberField.LiesOver.completionMap_coe w (realPlace ι E w) (WithAbs.toAbs w.1 b)
  rw [hbase, realCompletionToComplex_algebraMap, extensionEmbedding_algebraMap]
  exact DFunLike.congr_fun (realComplexEmbedding_comp_algebraMap ι E w) b

theorem projectUnit_infinite (w : NumberField.InfinitePlace F) (u : Ideles E) :
    (projectUnit F E _ (adeleInfiniteEvaluation F w) (ι.infinite w) u).val =
      realCompletionToClosure ι E w (u.val.1 (realPlace ι E w)) := by
  let ψ := (realCompletionToClosure ι E w).comp
    (adeleInfiniteEvaluation E (realPlace ι E w)).toRingHom
  refine projectUnit_val F E _ _ _ ψ (realCompletionToClosure_algebraMap ι E w) ?_ u
  intro b
  let q := realPlace ι E w
  change realCompletionToClosure ι E w
    (infiniteCompletionMap (algebraMap F E) q (b.1 (q.comap (algebraMap F E)))) = _
  rw [infiniteCompletionMap_comap_eq w q b.1]
  exact realCompletionToClosure_base ι E w (b.1 w)

attribute [local instance] relativeIdeleAction

variable (v : HeightOneSpectrum (𝓞 F)) (w : NumberField.InfinitePlace F)

theorem projectUnit_ofAdicCompletion (u : ((localPlace ι E v).adicCompletion E)ˣ) :
    projectUnit F E _ (adeleFiniteEvaluation F v) (ι.finite v)
      (IdeleGroup.ofAdicCompletion (𝓞 E) E (localPlace ι E v) u) =
    Units.map (completionEmbeddingOfAlgHom (placeEmbedding ι E v)).toMonoidHom u := by
  apply Units.ext
  rw [projectUnit_finite]
  exact congrArg (fun t => completionEmbeddingOfAlgHom (placeEmbedding ι E v) t.val)
    (ideleCoordinate_ofAdicCompletion_self _ u)

theorem projectUnit_ofCompletion (u : (realPlace ι E w).Completionˣ) :
    projectUnit F E _ (adeleInfiniteEvaluation F w) (ι.infinite w)
      (IdeleGroup.ofCompletion (𝓞 E) E (realPlace ι E w) u) =
    Units.map (realCompletionToClosure ι E w).toMonoidHom u := by
  apply Units.ext
  rw [projectUnit_infinite]
  exact congrArg (fun t => realCompletionToClosure ι E w t.val)
    (ideleInfiniteCoordinate_ofCompletion_self _ u)

theorem finite_of_infinite (a : Gal(E/F)) (u : (realPlace ι E w).Completionˣ) :
    projectUnit F E _ (adeleFiniteEvaluation F v) (ι.finite v)
      (a • IdeleGroup.ofCompletion (𝓞 E) E (realPlace ι E w) u) = 1 := by
  apply Units.ext
  rw [projectUnit_finite]
  change completionEmbeddingOfAlgHom (placeEmbedding ι E v)
    (finiteCompletionEquiv a.toRingEquiv (localPlace ι E v) 1) = 1
  rw [map_one, map_one]

theorem infinite_of_finite (a : Gal(E/F)) (u : ((localPlace ι E v).adicCompletion E)ˣ) :
    projectUnit F E _ (adeleInfiniteEvaluation F w) (ι.infinite w)
      (a • IdeleGroup.ofAdicCompletion (𝓞 E) E (localPlace ι E v) u) = 1 := by
  apply Units.ext
  rw [projectUnit_infinite]
  have h := ideleInfiniteCoordinate_relativeIdeleAut_eq_one a (realPlace ι E w)
    (ideleInfiniteCoordinate_ofAdicCompletion (localPlace ι E v) _ u)
  exact (congrArg (fun t => realCompletionToClosure ι E w t.val) h).trans (map_one _)

theorem finite_of_finite (v' : HeightOneSpectrum (𝓞 F)) (a : Gal(E/F))
    (h : finitePlaceEquiv a.toRingEquiv (localPlace ι E v') ≠ localPlace ι E v)
    (u : ((localPlace ι E v).adicCompletion E)ˣ) :
    projectUnit F E _ (adeleFiniteEvaluation F v') (ι.finite v')
      (a • IdeleGroup.ofAdicCompletion (𝓞 E) E (localPlace ι E v) u) = 1 := by
  apply Units.ext
  rw [projectUnit_finite]
  have he := ideleCoordinate_relativeIdeleAut_ofAdicCompletion_of_ne _ _ a h u
  exact (congrArg (fun t => completionEmbeddingOfAlgHom (placeEmbedding ι E v') t.val)
    he).trans (map_one _)

theorem infinite_of_infinite (w' : NumberField.InfinitePlace F) (a : Gal(E/F))
    (h : infinitePlaceEquiv a.toRingEquiv (realPlace ι E w') ≠ realPlace ι E w)
    (u : (realPlace ι E w).Completionˣ) :
    projectUnit F E _ (adeleInfiniteEvaluation F w') (ι.infinite w')
      (a • IdeleGroup.ofCompletion (𝓞 E) E (realPlace ι E w) u) = 1 := by
  apply Units.ext
  rw [projectUnit_infinite]
  have he := ideleInfiniteCoordinate_relativeIdeleAut_ofCompletion_of_ne a h u
  exact (congrArg (fun t => realCompletionToClosure ι E w' t.val) he).trans (map_one _)

theorem infinitePlace_ne (w' : NumberField.InfinitePlace F) (h : w' ≠ w) (a : Gal(E/F)) :
    infinitePlaceEquiv a.toRingEquiv (realPlace ι E w') ≠ realPlace ι E w := by
  have := IdeleGaloisDescentProof.liesOver_infinitePlaceEquiv a w' (realPlace ι E w')
  have hq := NumberField.InfinitePlace.LiesOver.comap_eq
    (infinitePlaceEquiv a.toRingEquiv (realPlace ι E w')) w'
  intro he
  rw [he, comap_realPlace_algebraMap] at hq
  exact h hq.symm

variable [IsGalois F E]

omit [NumberField E] in
theorem mem_real_range (hw : w.IsReal) (a : Gal(E/F))
    (ha : infinitePlaceEquiv a.toRingEquiv (realPlace ι E w) = realPlace ι E w) :
    a ∈ (realRestrictHom ι E w).range := by
  have h := (infinitePlaceEquiv_eq_self_iff a _).mp ha
  rw [← (realPlace ι E w).mk_embedding, NumberField.InfinitePlace.mem_stabilizer_mk_iff] at h
  rcases h with rfl | hc
  · exact ⟨1, map_one _⟩
  · exact ⟨closureConj w hw, (isConj_embedding_mk
      (isConj_realRestrict_closureConj ι E w hw)).ext hc⟩

omit [NumberField E] in
theorem real_restrict_injective (hw : w.IsReal) (hc : (realPlace ι E w).IsComplex) :
    Function.Injective (realRestrictHom ι E w) := by
  apply (injective_iff_map_eq_one _).mpr
  intro s hs
  rcases eq_one_or_eq_closureConj w hw s with h | rfl
  · exact h
  · have h : ComplexEmbedding.IsConj (realPlace ι E w).embedding
        (realRestrictHom ι E w (closureConj w hw)) :=
      isConj_embedding_mk (isConj_realRestrict_closureConj ι E w hw)
    rw [hs] at h
    exact ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hc)
      (NumberField.InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isConj_one_iff.mp h))).elim

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

/-- Restricting the decomposition map to the global splitting field agrees with
first restricting locally to its completion. -/
theorem finite_restrict (s : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)) :
    letI := completionAlgebra ι E v
    letI := isScalarTower_completionAlgebra ι E v
    AlgEquiv.restrictNormalHom E (decompositionMonoidHom (v.adicCompletion F) (ι.finite v) s) =
      FundamentalClass.decompositionHom v (localPlace ι E v)
        (AlgEquiv.restrictNormalHom ((localPlace ι E v).adicCompletion E) s) := by
  let _ := completionAlgebra ι E v
  let _ := isScalarTower_completionAlgebra ι E v
  apply AlgEquiv.ext
  intro x
  apply (placeEmbedding ι E v).injective
  have h₁ := AlgEquiv.restrictNormal_commutes
    (decompositionMonoidHom (v.adicCompletion F) (ι.finite v) s) E x
  have h₂ := AlgEquiv.restrictNormal_commutes s ((localPlace ι E v).adicCompletion E)
    (algebraMap E ((localPlace ι E v).adicCompletion E) x)
  change completionEmbeddingOfAlgHom (placeEmbedding ι E v) _ = _ at h₂
  change ι.finite v (algebraMap E (AlgebraicClosure F) _) =
    placeEmbedding ι E v (FundamentalClass.decompositionHom v (localPlace ι E v)
        (AlgEquiv.restrictNormalHom ((localPlace ι E v).adicCompletion E) s) x)
  rw [← completionEmbeddingOfAlgHom_algebraMap (placeEmbedding ι E v), algebraMap_decompositionHom]
  erw [h₁, decompositionMonoidHom_apply, h₂, completionEmbeddingOfAlgHom_algebraMap (placeEmbedding ι E v)]
  rfl

end Langlands.Stabilization.Elliptic.TorusTransfer
