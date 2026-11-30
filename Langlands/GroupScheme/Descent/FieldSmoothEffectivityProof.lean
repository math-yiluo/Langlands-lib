import Langlands.GroupScheme.Descent.DirectDatumSpreading
import Langlands.GroupScheme.Descent.FiniteAmpleInvariantCover
import Langlands.GroupScheme.Descent.FppfReverseRefinement
import Langlands.GroupScheme.Descent.FiniteCoefficientSeparatedGroup
import Langlands.GroupScheme.Descent.FieldSmoothEffectivityStatement
import Langlands.GroupScheme.FieldSmoothGroupAmple
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd
import Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone

/-! # Effective descent of smooth group schemes along field extensions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.Descent.FieldSmooth

section FiniteType

variable (K C : Type u) [Field K] [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
  [Nontrivial C]

/-- Along `Spec C ⟶ Spec K` for a nonzero finitely generated algebra `C` over a field `K`,
every Čech datum on a smooth, separated, quasi-compact group scheme has a solution whose
structure morphism is smooth, separated, locally of finite type and quasi-compact. -/
theorem exists_solution_of_finiteType (G : GroupScheme (Spec (CommRingCat.of C)))
    [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (D : Datum (Spec.map (CommRingCat.ofHom (algebraMap K C))) G) :
    ∃ s : Solution D, Smooth s.obj.X.hom ∧ IsSeparated s.obj.X.hom ∧
      LocallyOfFiniteType s.obj.X.hom ∧ QuasiCompact s.obj.X.hom := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  let : Field (C ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m)
      (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (C ⧸ m)
  let q : Spec (CommRingCat.of (C ⧸ m)) ⟶ Spec (CommRingCat.of C) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  have hq : q ≫ Spec.map (CommRingCat.ofHom (algebraMap K C)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (C ⧸ m))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have : IsFinite (q ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) := by
    rw [hq, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Flat (q ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) := by
    rw [hq, Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective (q ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) := by
    rw [hq]
    exact ⟨fun x ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have : LocallyOfFinitePresentation (q ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) := by
    rw [hq, LocallyOfFinitePresentation.SpecMap_iff]
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let Gq := (baseChange q).obj G
  have : Smooth Gq.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  have : IsSeparated Gq.X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom q))
  have : QuasiCompact Gq.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom q))
  have : IsLocallyNoetherian Gq.X.left := LocallyOfFiniteType.isLocallyNoetherian Gq.X.hom
  have : CompactSpace Gq.X.left := QuasiCompact.compactSpace_of_compactSpace Gq.X.hom
  have : IsNoetherian Gq.X.left := {}
  obtain ⟨L, hL⟩ := exists_isAmple_of_smooth (C ⧸ m) Gq
  obtain ⟨t, ht⟩ := (D.refine q).exists_solution_of_ample L hL inferInstance inferInstance
    inferInstance inferInstance
  exact ⟨D.fppfSolutionOfRefinement q t, ht⟩

end FiniteType

section Model

variable (K K' : Type u) [Field K] [Field K'] [Algebra K K']

private theorem smooth_of_iso {S : Scheme.{u}} {G H : GroupScheme S}
    (e : G ≅ H) (h : Smooth G.X.hom) : Smooth H.X.hom := by
  have sq : IsPullback e.inv.hom.hom.left H.X.hom G.X.hom (𝟙 S) :=
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    IsPullback.of_horiz_isIso
      ⟨by rw [Category.comp_id]; exact e.inv.hom.hom.w⟩
  exact MorphismProperty.of_isPullback sq h

/-- A smooth, separated, quasi-compact group scheme over a field extension `K'` of `K` is the
base change of a smooth, separated, finitely presented, quasi-compact group scheme over a
finitely generated `K`-subalgebra of `K'`. -/
theorem exists_smoothModel (G : GroupScheme (Spec (CommRingCat.of K'))) [Smooth G.X.hom]
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] :
    ∃ (C₀ : Subalgebra K K') (𝒢₀ : GroupScheme (Spec (CommRingCat.of C₀))), C₀.FG ∧
      Smooth 𝒢₀.X.hom ∧ IsSeparated 𝒢₀.X.hom ∧ LocallyOfFinitePresentation 𝒢₀.X.hom ∧
      QuasiCompact 𝒢₀.X.hom ∧
      Nonempty (G ≅ (baseChange (Spec.algebraMap C₀ K')).obj 𝒢₀) := by
  obtain ⟨M, -⟩ := FiniteCoefficient.exists_separatedGroupModel K K' G ∅
  let := M.separated
  let := M.finitePresentation
  let := M.quasiCompact
  have hsm : Smooth (pullback.snd M.group.X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap M.coefficients K')))) :=
    smooth_of_iso M.iso inferInstance
  let := hsm
  obtain ⟨V, hV, -, hVsm⟩ :=
    Smooth.exists_fg_subalgebra_of_smooth_pullback_snd M.group.X.hom (∅ : Finset K')
  have hcomp : Spec.algebraMap V K' ≫ Spec.algebraMap M.coefficients V =
      Spec.algebraMap M.coefficients K' := by
    rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  have hfg : (V.restrictScalars K).FG := by
    have h₁ : Algebra.FiniteType K M.coefficients :=
      (Subalgebra.fg_iff_finiteType _).mp M.finite
    have h₂ : Algebra.FiniteType M.coefficients V := (Subalgebra.fg_iff_finiteType _).mp hV
    have h₃ : Algebra.FiniteType K V := Algebra.FiniteType.trans h₁ h₂
    exact (Subalgebra.fg_iff_finiteType (V.restrictScalars K)).mpr h₃
  refine ⟨V.restrictScalars K, (baseChange (Spec.algebraMap M.coefficients V)).obj M.group,
    hfg, hVsm, ?_, ?_, ?_,
    ⟨M.iso ≪≫ (pullbackComparison (Spec.algebraMap M.coefficients V) (Spec.algebraMap V K')
      (Spec.algebraMap M.coefficients K') hcomp M.group).symm⟩⟩
  · exact inferInstanceAs
      (IsSeparated (pullback.snd M.group.X.hom (Spec.algebraMap M.coefficients V)))
  · exact inferInstanceAs (LocallyOfFinitePresentation
      (pullback.snd M.group.X.hom (Spec.algebraMap M.coefficients V)))
  · exact inferInstanceAs
      (QuasiCompact (pullback.snd M.group.X.hom (Spec.algebraMap M.coefficients V)))

end Model

section Stages

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] (C₀ : Subalgebra K K')

/-- The finitely generated `K`-subalgebras of `K'` containing `C₀`, ordered by inclusion. -/
abbrev StageIndex : Type u := {C : Subalgebra K K' // C.FG ∧ C₀ ≤ C}

/-- The subalgebra at a stage. -/
def stages : StageIndex C₀ →o Subalgebra K K' where
  toFun C := C.1
  monotone' _ _ h := h

@[simp] theorem stages_apply (C : StageIndex C₀) : stages C₀ C = C.1 := rfl

instance : IsDirected (StageIndex C₀) (· ≤ ·) where
  directed a b := ⟨⟨a.1 ⊔ b.1, a.2.1.sup b.2.1, le_sup_of_le_left a.2.2⟩,
    (le_sup_left : a.1 ≤ a.1 ⊔ b.1), (le_sup_right : b.1 ≤ a.1 ⊔ b.1)⟩

theorem stages_cover (hC₀ : C₀.FG) (a : K') : ∃ C : StageIndex C₀, a ∈ stages C₀ C := by
  classical
  refine ⟨⟨C₀ ⊔ Algebra.adjoin K ↑({a} : Finset K'),
    hC₀.sup (Subalgebra.fg_adjoin_finset _), le_sup_left⟩, ?_⟩
  show a ∈ C₀ ⊔ Algebra.adjoin K ↑({a} : Finset K')
  exact (le_sup_right : Algebra.adjoin K ↑({a} : Finset K') ≤ C₀ ⊔ _)
    (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self a)))

end Stages

open P2MW.S_AlgebraicGeometry_SubalgebraStages_nonempty_isLimit_cone.LimBC in
/-- Effective descent of smooth, separated group schemes of finite type along field
extensions (BLR §6.5 Theorem 1, field case, for groups). -/
theorem fieldSmoothGroupSchemeDescent : FieldSmoothGroupSchemeDescentStatement.{u} := by
  intro K K' _ _ _ G _ _ _ _ D
  obtain ⟨C₀, 𝒢₀, hC₀, _, _, _, _, ⟨e₀⟩⟩ := exists_smoothModel K K' G
  let S := stages C₀
  let i₀ : StageIndex C₀ := ⟨C₀, hC₀, le_rfl⟩
  have : Nonempty (StageIndex C₀) := ⟨i₀⟩
  obtain ⟨hc⟩ := nonempty_isLimit_specCone S (stages_cover C₀ hC₀)
  let Y := SubalgebraStages.specDiagram S
  let ρ : Y ⟶ (Functor.const (StageIndex C₀)ᵒᵖ).obj (Spec (CommRingCat.of K)) :=
    { app i := SubalgebraStages.specHom S i.unop
      naturality := by
        intro i j r
        change SubalgebraStages.specTrans S r.unop.le ≫ SubalgebraStages.specHom S j.unop =
          SubalgebraStages.specHom S i.unop ≫ 𝟙 _
        rw [Category.comp_id]
        exact SubalgebraStages.specTrans_specHom S r.unop.le }
  let τ : Y ⟶ (Functor.const (StageIndex C₀)ᵒᵖ).obj (Spec (CommRingCat.of C₀)) :=
    { app i := SubalgebraStages.specTrans S (i := i₀) (j := i.unop) i.unop.2.2
      naturality := by
        intro i j r
        change SubalgebraStages.specTrans S r.unop.le ≫
            SubalgebraStages.specTrans S (i := i₀) (j := j.unop) j.unop.2.2 =
          SubalgebraStages.specTrans S (i := i₀) (j := i.unop) i.unop.2.2 ≫ 𝟙 _
        rw [Category.comp_id, SubalgebraStages.specTrans_comp] }
  let c := SubalgebraStages.specCone S
  let p : c.pt ⟶ Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let lam : c.pt ⟶ Spec (CommRingCat.of C₀) := Spec.algebraMap C₀ K'
  have hp : ∀ i, c.π.app i ≫ ρ.app i = p := fun i =>
    SubalgebraStages.specLeg_specHom S i.unop
  have hlam : ∀ i, c.π.app i ≫ τ.app i = lam := fun i =>
    SubalgebraStages.specLeg_specTrans S (i := i₀) (j := i.unop) i.unop.2.2
  obtain ⟨j, Ej, hEj⟩ :=
    DirectDatum.exists_level_datum ρ τ hc p lam hp hlam 𝒢₀ (D.transport e₀)
  have : Algebra.FiniteType K (S j.unop) := (Subalgebra.fg_iff_finiteType _).mp j.unop.2.1
  have : Smooth ((baseChange (τ.app j)).obj 𝒢₀).X.hom :=
    inferInstanceAs (Smooth (pullback.snd 𝒢₀.X.hom (τ.app j)))
  have : IsSeparated ((baseChange (τ.app j)).obj 𝒢₀).X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd 𝒢₀.X.hom (τ.app j)))
  have : QuasiCompact ((baseChange (τ.app j)).obj 𝒢₀).X.hom :=
    inferInstanceAs (QuasiCompact (pullback.snd 𝒢₀.X.hom (τ.app j)))
  obtain ⟨s, _, _, _, _⟩ :=
    exists_solution_of_finiteType K (S j.unop) ((baseChange (τ.app j)).obj 𝒢₀) Ej
  have w : c.π.app j ≫ ρ.app j = p ≫ 𝟙 _ := by rw [hp j, Category.comp_id]
  refine ⟨((s.reindex p (c.π.app j) (𝟙 _) w).mapIso
      (pullbackComparison (τ.app j) (c.π.app j) lam (hlam j) 𝒢₀) hEj).mapIso e₀.symm
      (D.compatible_transport_inv e₀), ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (Smooth (pullback.snd s.obj.X.hom (𝟙 _)))
  · exact inferInstanceAs (IsSeparated (pullback.snd s.obj.X.hom (𝟙 _)))
  · exact inferInstanceAs (LocallyOfFiniteType (pullback.snd s.obj.X.hom (𝟙 _)))
  · exact inferInstanceAs (QuasiCompact (pullback.snd s.obj.X.hom (𝟙 _)))

end Langlands.GroupScheme.Descent.FieldSmooth
