import Langlands.GroupScheme.Loop.ReductiveConstant
import Langlands.GroupScheme.Reductive.LinearQuotientAffineProof
import Langlands.GroupScheme.Reductive.LinearQuotientAffineReduction
import Langlands.GroupScheme.HomogeneousQuotientAffineDescent
import Langlands.GroupScheme.Rational.MaximalTorusParameterExistenceProof
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # Linear embeddings with affine quotient over the disc -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.HomogeneousQuotientFromEmbedding

namespace Langlands.GroupScheme.Loop

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem fieldQuotient (K : Type u) [Field K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (hH : IsReductive H) :
    ∃ (r : ℕ) (ρ : MatrixRepresentation H (Fin r)), IsClosedSubgroup ρ ∧
      ∃ Q : HomogeneousQuotient ρ, IsAffineHom Q.scheme.hom := by
  let := hH.smooth
  let := hH.isAffineHom
  obtain ⟨r, ρ, hρ⟩ := affineLinearEmbeddingStatement K H inferInstance inferInstance
  let J := GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)
  let : Smooth J.X.hom := GeneralLinear.smoothStatement (Fin r) _
  let : IsAffineHom J.X.hom := GeneralLinear.isAffineHom_groupScheme (Fin r) _
  obtain ⟨Q, p, hs, hf, hc, hp, hsurj, hqc, hfib⟩ :=
    smoothSubgroupQuotientExistence K J H ρ hρ hH.smooth
  let D : HomogeneousQuotient ρ := ⟨Q, p, hs, hf, hc, hp, hsurj, hqc, hfib⟩
  refine ⟨r, ρ, hρ, D, ?_⟩
  let b := toAlgebraicClosure K
  have h := hH.isConnectedReductive_baseChange b
  let := h.smooth
  let := h.isAffineHom
  let : IsAffine ((baseChange b).obj H).X.left := isAffine_of_isAffineHom ((baseChange b).obj H).X.hom
  let : IsAffineHom ((baseChange b).obj J).X.hom :=
    MorphismProperty.pullback_snd J.X.hom b inferInstance
  let : IsAffine ((baseChange b).obj J).X.left := isAffine_of_isAffineHom ((baseChange b).obj J).X.hom
  have hgeom := isGeometricallyReductive_of_statement
    IndependentHaboush.reductiveGeometricReductivity h.isPseudoReductive
  have : IsAffine D.scheme.left := D.isAffine_of_fieldExtension (K := AlgebraicClosure K)
    (D.baseChange b) ((D.baseChange b).isAffine_of_geometricallyReductive hgeom)
  exact isAffineHom_of_isAffine D.scheme.hom

private theorem transportQuotient {S : Scheme.{u}} {H H' J J' : GroupScheme S}
    {i : H ⟶ J} (D : HomogeneousQuotient i) (hD : IsAffineHom D.scheme.hom)
    (e : H' ≅ H) (v : J ≅ J') :
    ∃ Q : HomogeneousQuotient (e.hom ≫ i ≫ v.hom), IsAffineHom Q.scheme.hom := by
  let := D.smooth_projection
  let := D.surjective_projection
  let := D.quasiCompact_projection
  have : IsIso v.inv.hom.hom.left := inferInstanceAs
    (IsIso ((Over.forget _).map ((Grp.forget _).map v.inv)))
  refine ⟨⟨D.scheme, v.inv.hom.hom ≫ D.projection, D.separated, D.locallyOfFiniteType,
    D.quasiCompact, ?_, ?_, ?_, ?_⟩, hD⟩
  · rw [Over.comp_left]; infer_instance
  · rw [Over.comp_left]; infer_instance
  · rw [Over.comp_left]; infer_instance
  · intro T g h
    rw [← Category.assoc, ← Category.assoc, D.fibers, SubgroupFunctor.range_iso_comp,
      MaximalTorusParameterExistence.mem_range_comp_iso_iff, MonObj.mul_comp, GrpObj.inv_comp]

/-- Over an equal-characteristic formal disc one can choose an actual closed linear
embedding with a smooth surjective right-coset projection to an affine scheme. -/
theorem reductiveQuotient (K : Type u) [Field K]
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))} (hG : IsReductive G) :
    ∃ (r : ℕ) (ρ : MatrixRepresentation G (Fin r)), IsClosedSubgroup ρ ∧
      ∃ Q : HomogeneousQuotient ρ, IsAffineHom Q.scheme.hom := by
  obtain ⟨H, hH, ⟨e⟩⟩ := reductiveConstant K hG
  obtain ⟨r, ρ, hρ, D, hD⟩ := fieldQuotient K hH
  let b := Spec.algebraMap K (PowerSeries K)
  let v := GeneralLinear.baseChangeIso (Fin r) b
  exact ⟨r, e.hom ≫ (baseChange b).map ρ ≫ v.hom, ((hρ.baseChange b).comp_iso v).iso_comp e,
    transportQuotient (D.baseChange b) (D.baseChange_isAffineHom b hD) e v⟩

end Langlands.GroupScheme.Loop
