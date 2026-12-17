import Langlands.AlgebraicGeometry.IndSchemeContinuity

/-! # Continuity on field points via affine charts -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}
    {G : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)
    (Q : IndSchemePresentation (k := CommRingCat.of K) G) (α : F ⟶ G)

private theorem affine_neighborhood {k : CommRingCat.{u}} (X : Over (Spec k)) (x : X.left) :
    ∃ (A : CommAlgCat.{u} k) (j : (algSpec k).obj (op A) ⟶ X),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left := by
  obtain ⟨i, y, rfl⟩ := X.left.affineCover.exists_eq x
  let f := X.left.affineCover.f i
  let U : Over (Spec k) := Over.mk (f ≫ X.hom)
  have h : (algSpec k).essImage U := essImage_algSpec.mpr (by
    change IsAffine (X.left.affineCover.X i)
    infer_instance)
  let e : (algSpec k).obj (op h.witness.unop) ≅ U := h.getIso
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨h.witness.unop, e.hom ≫ Over.homMk f rfl, ?_, ?_⟩
  · change IsOpenImmersion (e.hom.left ≫ f)
    infer_instance
  · refine ⟨e.inv.left y, ?_⟩
    change (e.inv.left ≫ e.hom.left ≫ f) y = f y
    rw [← Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.id_comp]

private theorem lift_ground_point {X Y : Over (Spec (CommRingCat.of K))}
    (j : Y ⟶ X) [IsOpenImmersion j.left]
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ X)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ Set.range j.left) :
    ∃ y : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y, y ≫ j = x := by
  have hr : Set.range x.left ⊆ Set.range j.left := by
    rintro _ ⟨p, rfl⟩
    rw [show p = IsLocalRing.closedPoint K from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
    exact hx
  let y := IsOpenImmersion.lift j.left x.left hr
  have hy : y ≫ j.left = x.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext hy⟩
  rw [← Over.w j, ← Category.assoc, hy, Over.w]

private theorem open_on_chart (n : ℕ) (A : CommAlgCat.{u} K)
    (j : (algSpec (CommRingCat.of K)).obj (op A) ⟶ P.X n)
    (U : Set (G.obj (CommAlgCat.of K K))) (hU : @IsOpen _ Q.geometricTopology U) :
    ∃ V : Set ((algSpec (CommRingCat.of K)).obj (op A)).left, IsOpen V ∧
      ∀ y : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶
        (algSpec (CommRingCat.of K)).obj (op A),
        y.left (IsLocalRing.closedPoint K) ∈ V ↔
          α.app (CommAlgCat.of K K) (P.points n _ (y ≫ j)) ∈ U := by
  obtain ⟨m, z, hz⟩ := Q.exhaustive A (α.app A (P.points n A j))
  unfold geometricTopology at hU
  obtain ⟨W, ho, hw⟩ := isOpen_iSup_iff.mp hU m
  refine ⟨z.left ⁻¹' W, ho.preimage z.left.continuous, ?_⟩
  intro y
  let f : A ⟶ CommAlgCat.of K K := (algSpec.fullyFaithful.preimage y).unop
  have ef : (algSpec (CommRingCat.of K)).map f.op = y := algSpec.fullyFaithful.map_preimage y
  have he : α.app (CommAlgCat.of K K) (P.points n _ (y ≫ j)) =
      Q.points m _ (y ≫ z) := by
    rw [← ef, ← P.natural, α.naturality_apply, ← hz, Q.natural]
  rw [he]
  exact Set.ext_iff.mp hw (y ≫ z)

private theorem continuous_app :
    @Continuous _ _ P.geometricTopology Q.geometricTopology (α.app (CommAlgCat.of K K)) := by
  refine continuous_def.mpr fun U hU => ?_
  unfold geometricTopology
  apply isOpen_iSup_iff.mpr
  intro n
  let _ := TopologicalSpace.induced (P.stageValue n) inferInstance
  change IsOpen ((P.points n (CommAlgCat.of K K)) ⁻¹' (α.app (CommAlgCat.of K K) ⁻¹' U))
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨A, j, hj, hjx⟩ := affine_neighborhood (P.X n) (P.stageValue n x)
  obtain ⟨V, hV, hv⟩ := open_on_chart P Q α n A j U hU
  refine ⟨P.stageValue n ⁻¹' (j.left '' V), ?_,
    ⟨j.left '' V, j.left.isOpenEmbedding.isOpenMap V hV, rfl⟩, ?_⟩
  · rintro x' ⟨t, ht, he⟩
    obtain ⟨y, rfl⟩ := lift_ground_point j x' ⟨t, he⟩
    have hty : t = y.left (IsLocalRing.closedPoint K) := j.left.isOpenEmbedding.injective he
    exact (hv y).mp (hty ▸ ht)
  · obtain ⟨y, rfl⟩ := lift_ground_point j x hjx
    exact ⟨_, (hv y).mpr hx, rfl⟩

/-- Natural transformations act continuously and the final topology is intrinsic. -/
theorem geometricContinuity : GeometricContinuityStatement.{u,v} := by
  intro K _ F P
  refine ⟨fun Q α => continuous_app P Q α, ?_⟩
  intro P'
  exact le_antisymm (continuous_id_iff_le.mp (continuous_app P P' (𝟙 F)))
    (continuous_id_iff_le.mp (continuous_app P' P (𝟙 F)))

end Langlands.IndSchemePresentation
