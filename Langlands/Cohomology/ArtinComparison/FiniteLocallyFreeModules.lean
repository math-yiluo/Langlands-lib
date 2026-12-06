import Langlands.Cohomology.ArtinComparison.AnalyticFrameTransport
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Finite locally free sheaves of modules on a space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

/-- Local triviality by finite free sheaves of modules on the site of opens. -/
def IsFiniteLocallyFreeModule {X : TopCat.{0}}
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    (M : SheafOfModules.{0} S) : Prop :=
  ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (d : ℕ), Nonempty (free (Fin d) ≅ M.over U)

theorem IsFiniteLocallyFreeModule.of_iso {X : TopCat.{0}}
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {M N : SheafOfModules.{0} S} (e : M ≅ N) (hM : IsFiniteLocallyFreeModule M) :
    IsFiniteLocallyFreeModule N := by
  intro x
  obtain ⟨U, hx, d, ⟨b⟩⟩ := hM x
  exact ⟨U, hx, d, ⟨b ≪≫ (overFunctor S U).mapIso e⟩⟩

section Presentation

section Site

variable {C : Type*} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  {R : Sheaf J RingCat.{0}}

/-- A finite free trivialization, viewed as a presentation with no relations. -/
def presentationOfFreeIso {M : SheafOfModules.{0} R} {d : ℕ} (b : free (Fin d) ≅ M) :
    M.Presentation :=
  presentationOfIsCokernelFree (0 : free (Fin 0) ⟶ free (Fin d)) b.hom (by simp) <|
    CokernelCofork.IsColimit.ofπ _ _ (fun f _ ↦ b.inv ≫ f) (by simp)
      (fun _ _ m hm ↦ by rw [← hm, Iso.inv_hom_id_assoc])

instance presentationOfFreeIso_isFinite {M : SheafOfModules.{0} R}
    {d : ℕ} (b : free (Fin d) ≅ M) : (presentationOfFreeIso b).IsFinite where
  isFiniteType_generators := ⟨show Finite (Fin d) from inferInstance⟩
  isFiniteType_relations := ⟨show Finite (Fin 0) from inferInstance⟩

end Site

variable {X : TopCat.{0}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}

/-- A finite locally free sheaf is locally finitely presented. -/
theorem IsFiniteLocallyFreeModule.isFinitePresentation {M : SheafOfModules.{0} S}
    (hM : IsFiniteLocallyFreeModule M) : M.IsFinitePresentation := by
  choose U hx d hb using hM
  let q : M.QuasicoherentData :=
    { I := X
      X := U
      coversTop := (Opens.coversTop_iff (X : Type) U).mpr <| by
        apply top_unique
        intro x _
        exact Opens.mem_iSup.mpr ⟨x, hx x⟩
      presentation x := presentationOfFreeIso (hb x).some }
  exact ⟨q, ⟨fun x ↦ inferInstanceAs (presentationOfFreeIso (hb x).some).IsFinite⟩⟩

end Presentation

section Analytic

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
  {s : complexHolomorphicSheaf R ⟶ A}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- A frame in the sectionwise sense gives a finite free trivialization of the
underlying module on the open. -/
theorem IsAnalyticAlgebraFrame.nonempty_freeIso {V : Opens (complexPoints R)} {d : ℕ}
    {a : Fin d → A.presheaf.obj (op V)} (ha : IsAnalyticAlgebraFrame s a) :
    Nonempty (free (Fin d) ≅ (analyticAlgebraModule s).over V) := by
  let M := (analyticAlgebraModule s).over V
  let sections (j : Fin d) : M.sections := PresheafOfModules.sectionsMk
    (fun W ↦ A.presheaf.map W.unop.hom.op (a j)) <| by
      intro W W' i
      change A.presheaf.map i.unop.left.op (A.presheaf.map W.unop.hom.op (a j)) =
        A.presheaf.map W'.unop.hom.op (a j)
      rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]
  let v : free (Fin d) ⟶ M := M.freeHomEquiv.symm sections
  have hv (W : (Over V)ᵒᵖ) : Function.Bijective (v.val.app W) := by
    let b := freeSectionsBasis (Iso.refl (free (R := (complexHolomorphicRings R).over V)
      (Fin d))) W
    have hgen (j : Fin d) :
        v.val.app W (b j) = (sections j).val W := by
      have h := unitHomEquiv_symm_freeHomEquiv_apply v j
      rw [show M.freeHomEquiv v j = sections j from congrFun (M.freeHomEquiv.apply_symm_apply _) j]
        at h
      change v.val.app W (freeSectionsBasis (Iso.refl (free (Fin d))) W j) = _
      rw [freeSectionsBasis_apply, Iso.refl_hom, Category.comp_id]
      change (ιFree j ≫ v).val.app W (1 : ((complexHolomorphicRings R).over V).obj.obj W) = _
      rw [← h, ← M.unitHomEquiv_apply_coe, Equiv.apply_symm_apply]
    rw [← Function.Bijective.of_comp_iff (v.val.app W) b.equivFun.symm.bijective]
    have h : (fun c ↦ v.val.app W (b.equivFun.symm c)) =
        analyticSectionLinearCombination s W.unop.hom a := by
      funext c
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hgen]
      rfl
    change Function.Bijective (fun c ↦ v.val.app W (b.equivFun.symm c))
    rw [h]
    exact ha W.unop.left W.unop.hom
  let component (W : (Over V)ᵒᵖ) := (LinearEquiv.ofBijective (v.val.app W).hom (hv W)).toModuleIso
  exact ⟨(fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk component (fun {_ _} i ↦ v.val.naturality i))⟩

/-- The finite local frame condition for an analytic algebra agrees with local
triviality of its underlying module. -/
theorem isFiniteLocallyFreeAnalyticAlgebra_iff_module :
    IsFiniteLocallyFreeAnalyticAlgebra s ↔ IsFiniteLocallyFreeModule (analyticAlgebraModule s) := by
  constructor
  · intro h x
    obtain ⟨V, hx, d, a, ha⟩ := h x
    exact ⟨V, hx, d, IsAnalyticAlgebraFrame.nonempty_freeIso ha⟩
  · intro h x
    obtain ⟨V, hx, d, ⟨b⟩⟩ := h x
    exact ⟨V, hx, d, analyticFrameOfFree b, isAnalyticAlgebraFrame_analyticFrameOfFree b⟩

end Analytic

section Affine

/-- The finite free trivialization at a point of a scheme can be chosen on an affine open. -/
theorem IsFiniteLocallyFreeModule.exists_affine_trivialization {X : Scheme} {F : X.Modules}
    (hF : IsFiniteLocallyFreeModule F) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U) (d : ℕ),
      Nonempty (free (Fin d) ≅ F.over U) := by
  obtain ⟨V, hxV, d, ⟨b⟩⟩ := hF x
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let i : U ⟶ V := homOfLE hUV
  let G := overMap X.ringCatSheaf i
  refine ⟨U, hxU, hU, d, ⟨?_⟩⟩
  exact mapFreeIso G (Fin d) (overMapUnitIso (R := X.ringCatSheaf) i).symm ≪≫ G.mapIso b ≪≫
    (overFunctorMap X.ringCatSheaf i).app F

/-- A finite locally free algebraization of the module underlying an analytic
algebra supplies a regular frame atlas. -/
theorem nonempty_algebraicFrameAtlas_of_finiteLocallyFree {R : Over (Spec (.of ℂ))}
    {A : (complexPoints R).Sheaf CommRingCat} {s : complexHolomorphicSheaf R ⟶ A}
    {F : R.left.Modules} (e : (complexModuleAnalytification R).obj F ≅ analyticAlgebraModule s)
    (hF : IsFiniteLocallyFreeModule F) : Nonempty (AlgebraicFrameAtlas s) := by
  choose U hx hAff d hb using hF.exists_affine_trivialization
  have hCov : ⨆ x, U x = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  exact ⟨algebraicFrameAtlas_of_analytification e U hAff hCov d (fun x ↦ (hb x).some)⟩

end Affine

end Langlands.Cohomology.ArtinComparison
