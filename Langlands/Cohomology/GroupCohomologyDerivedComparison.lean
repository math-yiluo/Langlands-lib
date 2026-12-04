import Langlands.Cohomology.RightDerivedSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! # Derived invariants after taking sections on a cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology

open DerivedPlus

variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  {R G : Type} [CommRing R] [Group G]
  (T : C ⥤ Rep.{0} R G) [T.Additive] [PreservesFiniteLimits T]

/-- The underlying modules of a functor to representations. -/
abbrev repUnderlying : C ⥤ ModuleCat.{0} R := T ⋙ forget₂ (Rep.{0} R G) (ModuleCat.{0} R)

/-- The invariants of a functor to representations. -/
abbrev repInvariants : C ⥤ ModuleCat.{0} R := T ⋙ Rep.invariantsFunctor R G


private def exactCokernelIso {S : ShortComplex (ModuleCat.{0} R)} (hS : S.Exact) [Epi S.g] :
    cokernel S.f ≅ S.X₃ := colimit.isoColimitCocone ⟨_, hS.gIsCokernel⟩

private theorem shortExact_rep_of_acyclic {S : ShortComplex C} (hS : S.ShortExact)
    (h : IsZero (((repUnderlying T).rightDerived 1).obj S.X₁)) : (S.map T).ShortExact := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard (ModuleCat.{0} R)
  have he : Epi (((repUnderlying T).rightDerived 0).map S.g) :=
    (rightDerived_exact₃ (repUnderlying T) hS 0 1 rfl).epi_f (h.eq_of_tgt _ _)
  have hm : ((repUnderlying T).rightDerived 0).map S.g ≫
      (repUnderlying T).rightDerivedZeroIsoSelf.hom.app S.X₃ =
      (repUnderlying T).rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ (repUnderlying T).map S.g :=
    (repUnderlying T).rightDerivedZeroIsoSelf.hom.naturality S.g
  have hg : Epi ((repUnderlying T).map S.g) := by
    have : Epi ((repUnderlying T).rightDerivedZeroIsoSelf.hom.app S.X₂ ≫
        (repUnderlying T).map S.g) := by
      rw [← hm]
      infer_instance
    exact epi_of_epi ((repUnderlying T).rightDerivedZeroIsoSelf.hom.app S.X₂) _
  have hf : Mono (T.map S.f) := by
    let := hS.mono_f
    exact T.map_mono S.f
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel (S.map T)
      (isLimitForkMapOfIsLimit' T S.zero hS.fIsKernel)) hf
    ((Rep.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective _).1 hg))

set_option maxHeartbeats 600000 in
/-- If the underlying section functor is acyclic on `A` and sections of injectives
are group-cohomologically acyclic, the right derived invariant sections of `A`
are the group cohomology of its sections. The comparison uses the two long exact
sequences, with degree one given by the same cokernel in both sequences. -/
def groupCohomologyIsoOfSectionAcyclic (A : C)
    (hA : ∀ i, IsZero (((repUnderlying T).rightDerived (i + 1)).obj A))
    (hI : ∀ (I : C) [Injective I] (i : ℕ), IsZero (groupCohomology (T.obj I) (i + 1)))
    (n : ℕ) : ((repInvariants T).rightDerived n).obj A ≅ groupCohomology (T.obj A) n := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard (ModuleCat.{0} R)
  induction n generalizing A with
  | zero =>
    exact (repInvariants T).rightDerivedZeroIsoSelf.app A ≪≫ (groupCohomology.H0Iso (T.obj A)).symm
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A)) (cokernel.condition _)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance
    let := (inferInstance : Injective S.X₂)
    have hTS := shortExact_rep_of_acyclic T hS (hA 0)
    cases n with
    | zero =>
      let e (B : C) : ((repInvariants T).rightDerived 0).obj B ≅ groupCohomology (T.obj B) 0 :=
        (repInvariants T).rightDerivedZeroIsoSelf.app B ≪≫ (groupCohomology.H0Iso (T.obj B)).symm
      let E := ShortComplex.mk _ _ (rightDerived_map_comp_δ (repInvariants T) hS 0 1 rfl)
      let D := groupCohomology.mapShortComplex₃ hTS (i := 0) (j := 1) rfl
      have he : E.Exact := rightDerived_exact₃ (repInvariants T) hS 0 1 rfl
      have hd : D.Exact := groupCohomology.mapShortComplex₃_exact hTS rfl
      let : Epi E.g := epi_rightDerivedδ_of_isZero (repInvariants T) hS 0 1 rfl
        ((repInvariants T).isZero_rightDerived_obj_injective_succ 0 S.X₂)
      let : Epi D.g := (groupCohomology.mapShortComplex₁_exact hTS (i := 0) (j := 1) rfl).epi_f
        ((hI S.X₂ 0).eq_of_tgt _ _)
      refine (exactCokernelIso he).symm ≪≫ cokernel.mapIso E.f D.f (e S.X₂) (e S.X₃) ?_ ≪≫
        exactCokernelIso hd
      have hDf : D.f = groupCohomology.map (MonoidHom.id G) (T.map S.g) 0 := rfl
      have h1 : (groupCohomology.H0Iso (T.obj S.X₂)).inv ≫ D.f =
          (Rep.invariantsFunctor R G).map (T.map S.g) ≫
            (groupCohomology.H0Iso (T.obj S.X₃)).inv := by
        rw [hDf, Iso.inv_comp_eq, ← Category.assoc,
          ← groupCohomology.map_id_comp_H0Iso_hom, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      simp only [e, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc, h1]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      exact (repInvariants T).rightDerivedZeroIsoSelf.hom.naturality S.g
    | succ k =>
      have hQ (i : ℕ) : IsZero (((repUnderlying T).rightDerived (i + 1)).obj S.X₃) :=
        (rightDerived_exact₃ (repUnderlying T) hS (i + 1) (i + 2) rfl).isZero_X₂
          (((repUnderlying T).isZero_rightDerived_obj_injective_succ i S.X₂).eq_of_src _ _)
          ((hA (i + 1)).eq_of_tgt _ _)
      haveI := isIso_rightDerivedδ_of_isZero (repInvariants T) hS (k + 1) (k + 2) rfl
        ((repInvariants T).isZero_rightDerived_obj_injective_succ k S.X₂)
        ((repInvariants T).isZero_rightDerived_obj_injective_succ (k + 1) S.X₂)
      let d := groupCohomology.δ hTS (k + 1) (k + 2) rfl
      haveI : Mono d := (groupCohomology.mapShortComplex₃_exact hTS
        (i := k + 1) (j := k + 2) rfl).mono_g ((hI S.X₂ k).eq_of_src _ _)
      haveI : Epi d := (groupCohomology.mapShortComplex₁_exact hTS
        (i := k + 1) (j := k + 2) rfl).epi_f ((hI S.X₂ (k + 1)).eq_of_tgt _ _)
      letI : IsIso d := isIso_of_mono_of_epi d
      exact (asIso (rightDerivedδ (repInvariants T) hS (k + 1) (k + 2) rfl)).symm ≪≫
        ih S.X₃ hQ ≪≫ asIso d

end Langlands.Cohomology
