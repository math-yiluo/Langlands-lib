import Langlands.AlgebraicGeometry.IndSchemeClosedEmbedding
import Langlands.AlgebraicGeometry.IndSchemeContinuityProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.ClosedSubfunctorProof

/-! # Closed embeddings via the stages of a closed subfunctor -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}

private theorem lift_closed_point {X Y : Over (Spec (CommRingCat.of K))}
    (j : Y ⟶ X) [IsClosedImmersion j.left]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ X)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ Set.range j.left) :
    ∃ y : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y, y ≫ j = x := by
  have hs : Surjective (pullback.fst x.left j.left) := by
    rw [surjective_iff]
    intro p
    change p ∈ Set.range (pullback.fst x.left j.left)
    rw [Scheme.Pullback.range_fst,
      show p = IsLocalRing.closedPoint K from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
    exact hx
  have hr : IsReduced ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
  have hi : IsIso (pullback.fst x.left j.left) :=
    isIso_of_isClosedImmersion_of_surjective _
  let y := inv (pullback.fst x.left j.left) ≫ pullback.snd x.left j.left
  have hy : y ≫ j.left = x.left := by
    unfold y
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext hy⟩
  rw [← Over.w j, ← Category.assoc, hy, Over.w]

private theorem closed_stages (P : IndSchemePresentation (k := CommRingCat.of K) F)
    (S : Set (F.obj (CommAlgCat.of K K))) :
    @IsClosed _ P.geometricTopology S ↔ ∀ n, ∃ W : Set (P.X n).left, IsClosed W ∧
      P.stageValue n ⁻¹' W = P.points n (CommAlgCat.of K K) ⁻¹' S := by
  unfold geometricTopology
  simp only [isClosed_iSup_iff, isClosed_coinduced, isClosed_induced_iff]

open ClosedSubfunctor

/-- The field points of a closed subfunctor form a closed subspace. -/
theorem geometricClosedEmbedding : GeometricClosedEmbeddingStatement.{u, v} := by
  intro K _ F G α h P Q
  let _ := P.geometricTopology
  let _ := Q.geometricTopology
  refine _root_.Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((geometricContinuity P).1 Q α) (h.1 _) ?_
  intro S hS
  let R := presentation h Q
  change @IsClosed _ P.geometricTopology S at hS
  rw [(geometricContinuity P).2 R] at hS
  apply (closed_stages Q _).mpr
  intro n
  obtain ⟨W, hW, eW⟩ := (closed_stages R S).mp hS n
  let i := stageι h Q n
  let A := CommAlgCat.of K K
  have compat (y : R.StagePoints n) :
      α.app A (R.points n A y) = Q.points n A (y ≫ i) :=
    app_closedPoints (ofStage Q n) (isClosed_ofStage h Q n) A y
  have mem (y : R.StagePoints n) : R.stageValue n y ∈ W ↔ R.points n A y ∈ S :=
    Set.ext_iff.mp eW y
  refine ⟨i.left '' W, i.left.isClosedEmbedding.isClosedMap W hW, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨y, rfl⟩ := lift_closed_point i x ⟨t, he⟩
    have et : t = R.stageValue n y := i.left.isClosedEmbedding.injective he
    exact ⟨_, (mem y).mp (et ▸ ht), compat y⟩
  · rintro ⟨z, hz, he⟩
    have hx := (mem_range_iff_le_ker (ofStage Q n) (isClosed_ofStage h Q n) x).mp ⟨z, he⟩
    let y := liftClosedPart (ofStage Q n) (isClosed_ofStage h Q n) x hx
    have ey : y ≫ i = x :=
      liftClosedPart_closedPartι (ofStage Q n) (isClosed_ofStage h Q n) x hx
    have ez : R.points n A y = z := by
      apply h.1 A
      exact (compat y).trans ((congrArg (Q.points n A) ey).trans he.symm)
    refine ⟨R.stageValue n y, (mem y).mpr (ez.symm ▸ hz), ?_⟩
    exact congrArg (Q.stageValue n) ey

end Langlands.IndSchemePresentation
