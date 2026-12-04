import Langlands.Cohomology.DerivedPlusMorphismHomology
import Langlands.Cohomology.RightDerivedAdditive
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-! # Sections of an injective complex with homology in degrees zero and one -/

noncomputable section

universe w w' u v u' v'

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Langlands.Cohomology.TwoDegreeResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

private def step : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) where
  f := Nat.succ
  injective_f := Nat.succ_injective
  rel h := congrArg Nat.succ h

private instance : step.IsRelIff where
  rel' _ _ h := Nat.succ.inj h

private def shiftedHomologyIso (L : CochainComplex D ℕ) (n : ℕ) :
    (L.restriction step).homology (n + 1) ≅ L.homology (n + 2) :=
  L.restrictionHomologyIso step n (n + 1) (n + 2)
    ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl)
    (i' := n + 1) (j' := n + 2) (k' := n + 3) rfl rfl rfl
    ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl)

private theorem shiftedHomologyIso_hom_commutes {L L' : CochainComplex D ℕ}
    (a : L ⟶ L') (n : ℕ) :
    homologyMap (restrictionMap a step) (n + 1) ≫ (shiftedHomologyIso L' n).hom =
      (shiftedHomologyIso L n).hom ≫ homologyMap a (n + 2) := by
  let e (K : CochainComplex D ℕ) := K.restrictionCyclesIso step (n + 1) (n + 2)
    (by simp) (j' := n + 2) (k' := n + 3) rfl rfl (by simp)
  have hc : cyclesMap (restrictionMap a step) (n + 1) ≫ (e L').hom =
      (e L).hom ≫ cyclesMap a (n + 2) := by
    apply (cancel_mono (L'.iCycles (n + 2))).mp
    simp only [e, Category.assoc, restrictionCyclesIso_hom_iCycles,
      restrictionCyclesIso_hom_iCycles_assoc, cyclesMap_i, cyclesMap_i_assoc]
    simp [restrictionXIso, restrictionMap, step]
  apply (cancel_epi ((L.restriction step).homologyπ (n + 1))).mp
  simp only [shiftedHomologyIso, homologyπ_naturality_assoc,
    homologyπ_restrictionHomologyIso_hom, homologyπ_restrictionHomologyIso_hom_assoc]
  change cyclesMap (restrictionMap a step) (n + 1) ≫ (e L').hom ≫ L'.homologyπ (n + 2) =
    (e L).hom ≫ L.homologyπ (n + 2) ≫ homologyMap a (n + 2)
  rw [reassoc_of% hc, homologyπ_naturality]

variable (K : CochainComplex C ℕ)

/-- The first part of the resolution, from zeroth cycles to first boundaries. -/
def firstBoundarySequence : ShortComplex C :=
  ShortComplex.mk (K.iCycles 0) (factorThruImage (K.toCycles 0 1)) (by
    rw [← cancel_mono (image.ι (K.toCycles 0 1)), ← cancel_mono (K.iCycles 1)]
    simp only [Category.assoc, image.fac_assoc, HomologicalComplex.toCycles_i, zero_comp,
      HomologicalComplex.iCycles_d])

omit [EnoughInjectives C] in
theorem firstBoundarySequence_shortExact : (firstBoundarySequence K).ShortExact := by
  let h := K.toCycles 0 1
  have he ⦃W : C⦄ (a : W ⟶ K.X 0) :
      a ≫ K.d 0 1 = 0 ↔ a ≫ factorThruImage h = 0 := by
    rw [← cancel_mono (image.ι h), ← cancel_mono (K.iCycles 1)]
    simp only [Category.assoc, image.fac_assoc, HomologicalComplex.toCycles_i, zero_comp, h]
  have hk : IsLimit (KernelFork.ofι (firstBoundarySequence K).f (firstBoundarySequence K).zero) :=
    KernelFork.isLimitOfIsLimitOfIff' (K.cyclesIsKernel 0 1 ((ComplexShape.up ℕ).next_eq' rfl)) _ he
  exact ShortComplex.ShortExact.mk' ((firstBoundarySequence K).exact_of_f_is_kernel hk)
    (Fork.IsLimit.mono hk) (inferInstanceAs (Epi (factorThruImage h)))

/-- The first homology as the quotient of cycles by boundaries. -/
def firstHomologySequence : ShortComplex C :=
  ShortComplex.mk (image.ι (K.toCycles 0 1)) (K.homologyπ 1) (by
    rw [← cancel_epi (factorThruImage (K.toCycles 0 1)), image.fac_assoc,
      comp_zero, HomologicalComplex.toCycles_comp_homologyπ])

omit [EnoughInjectives C] in
theorem firstHomologySequence_shortExact : (firstHomologySequence K).ShortExact := by
  let h := K.toCycles 0 1
  have he ⦃W : C⦄ (a : K.cycles 1 ⟶ W) : h ≫ a = 0 ↔ image.ι h ≫ a = 0 := by
    rw [← cancel_epi (factorThruImage h), image.fac_assoc, comp_zero]
  have hk : IsColimit (CokernelCofork.ofπ (firstHomologySequence K).g
      (firstHomologySequence K).zero) :=
    CokernelCofork.isColimitOfIsColimitOfIff' (K.homologyIsCokernel 0 1 ((ComplexShape.up ℕ).prev_eq' rfl)) _ he
  exact ShortComplex.ShortExact.mk' ((firstHomologySequence K).exact_of_g_is_cokernel hk)
    (inferInstanceAs (Mono (image.ι h))) (Cofork.IsColimit.epi hk)

/-- After omitting degree zero, an injective complex exact above degree one
resolves its first cycle object. -/
def firstCyclesResolution (hinj : ∀ i, Injective (K.X i)) (hex : ∀ i, K.ExactAt (i + 2)) :
    InjectiveResolution (K.cycles 1) where
  cocomplex := K.restriction step
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨K.iCycles 1, K.iCycles_d 1 2⟩
  injective i := hinj (i + 1)
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
        · refine (ShortComplex.exact_and_mono_f_iff_of_iso
            (S₂ := ShortComplex.mk (K.iCycles 1) (K.d 1 2) (K.iCycles_d 1 2)) ?_).2
            ⟨?_, by dsimp; infer_instance⟩
          · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
              (by
                simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
                exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := K.restriction step)
                  (K.iCycles 1) _).symm)
              (by simp [HomologicalComplex.restriction, step])
          · exact ShortComplex.exact_of_f_is_kernel _
              (K.cyclesIsKernel 1 2 ((ComplexShape.up ℕ).next_eq' rfl))
        all_goals simp [HomologicalComplex.restriction, step]
    | succ n =>
        rw [quasiIsoAt_iff_exactAt]
        · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
              ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl),
            ShortComplex.exact_iff_of_iso (HomologicalComplex.restriction.sc'Iso K step
              n (n + 1) (n + 2) (i' := n + 1) (j' := n + 2) (k' := n + 3) rfl rfl rfl
              ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl))]
          exact (K.exactAt_iff' (n + 1) (n + 2) (n + 3) ((ComplexShape.up ℕ).prev_eq' rfl)
            ((ComplexShape.up ℕ).next_eq' rfl)).mp (hex n)
        · apply CochainComplex.exactAt_succ_single_obj⟩

variable (Γ : C ⥤ D) [Γ.Additive]
  (hinj : ∀ i, Injective (K.X i)) (hex : ∀ i, K.ExactAt (i + 2))

/-- In degrees at least two, sections of the complex compute derived sections
of its first cycles with a shift by one. -/
def derivedFirstCyclesIso (n : ℕ) :
    (Γ.rightDerived (n + 1)).obj (K.cycles 1) ≅
      ((Γ.mapHomologicalComplex _).obj K).homology (n + 2) :=
  (firstCyclesResolution K hinj hex).isoRightDerivedObj Γ (n + 1) ≪≫
    shiftedHomologyIso ((Γ.mapHomologicalComplex _).obj K) n

private theorem derivedFirstCyclesIso_hom_commutes {Δ : C ⥤ D} [Δ.Additive] (τ : Γ ⟶ Δ)
    (n : ℕ) :
    (NatTrans.rightDerived τ (n + 1)).app (K.cycles 1) ≫
        (derivedFirstCyclesIso K Δ hinj hex n).hom =
      (derivedFirstCyclesIso K Γ hinj hex n).hom ≫
        homologyMap ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app K) (n + 2) := by
  rw [InjectiveResolution.rightDerived_app_eq τ (firstCyclesResolution K hinj hex) (n + 1)]
  simp only [derivedFirstCyclesIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (((firstCyclesResolution K hinj hex).isoRightDerivedObj Γ (n + 1)).hom ≫ ·)
    (shiftedHomologyIso_hom_commutes ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app K) n)

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

private def boundaryShiftIso (n : ℕ) :
    (Γ.rightDerived (n + 1)).obj (firstBoundarySequence K).X₃ ≅
      (Γ.rightDerived (n + 2)).obj (K.homology 0) := by
  let a := DerivedPlus.rightDerivedδ Γ (firstBoundarySequence_shortExact K) (n + 1) (n + 2) rfl
  have ha : IsIso a := DerivedPlus.isIso_rightDerivedδ_of_isZero Γ
    (firstBoundarySequence_shortExact K) (n + 1) (n + 2) rfl
    (by have := hinj 0; exact Γ.isZero_rightDerived_obj_injective_succ n (K.X 0))
    (by have := hinj 0; exact Γ.isZero_rightDerived_obj_injective_succ (n + 1) (K.X 0))
  exact asIso a ≪≫ (Γ.rightDerived (n + 2)).mapIso K.isoHomologyπ₀

/-- The two-term edge sequence. Its outer terms are the derived sections of
homology in degrees zero and one of the original complex. -/
def edgeSequence (n : ℕ) : ShortComplex D :=
  let e := boundaryShiftIso K Γ hinj n
  let t := derivedFirstCyclesIso K Γ hinj hex n
  let S := firstHomologySequence K
  ShortComplex.mk (e.inv ≫ (Γ.rightDerived (n + 1)).map S.f ≫ t.hom)
    (t.inv ≫ (Γ.rightDerived (n + 1)).map S.g) (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, S.zero,
        Functor.map_zero, comp_zero])

/-- The edge sequence is exact at the sections of the original complex. -/
theorem edgeSequence_exact (n : ℕ) : (edgeSequence K Γ hinj hex n).Exact := by
  let S := firstHomologySequence K
  have h : (S.map (Γ.rightDerived (n + 1))).Exact :=
    DerivedPlus.rightDerived_exact₂ Γ (firstHomologySequence_shortExact K) (n + 1)
  let e := boundaryShiftIso K Γ hinj n
  let t := derivedFirstCyclesIso K Γ hinj hex n
  refine (ShortComplex.exact_iff_of_iso (S₁ := S.map (Γ.rightDerived (n + 1)))
    (S₂ := edgeSequence K Γ hinj hex n)
    (ShortComplex.isoMk e t (Iso.refl _) ?_ ?_)).mp h
  · exact Iso.hom_inv_id_assoc e _
  · exact (Iso.hom_inv_id_assoc t _).trans (Category.comp_id _).symm

private theorem boundaryShiftIso_hom_commutes {Δ : C ⥤ D} [Δ.Additive] (τ : Γ ⟶ Δ)
    (n : ℕ) :
    (NatTrans.rightDerived τ (n + 1)).app (firstBoundarySequence K).X₃ ≫
        (boundaryShiftIso K Δ hinj n).hom =
      (boundaryShiftIso K Γ hinj n).hom ≫ (NatTrans.rightDerived τ (n + 2)).app (K.homology 0) := by
  simp only [boundaryShiftIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [← DerivedPlus.rightDerivedδ_commutes_assoc τ (firstBoundarySequence_shortExact K)
    (n + 1) (n + 2) rfl, NatTrans.naturality]

/-- The two-row edge sequence is natural in an additive functor of sections. -/
def edgeSequenceMap {Δ : C ⥤ D} [Δ.Additive] (τ : Γ ⟶ Δ) (n : ℕ) :
    edgeSequence K Γ hinj hex n ⟶ edgeSequence K Δ hinj hex n := by
  let S := firstHomologySequence K
  let T := NatTrans.rightDerived τ (n + 1)
  let d := (NatTrans.rightDerived τ (n + 2)).app (K.homology 0)
  let a := homologyMap ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app K) (n + 2)
  let eF := boundaryShiftIso K Γ hinj n
  let eG := boundaryShiftIso K Δ hinj n
  let tF := derivedFirstCyclesIso K Γ hinj hex n
  let tG := derivedFirstCyclesIso K Δ hinj hex n
  have he : eF.inv ≫ T.app S.X₁ = d ≫ eG.inv :=
    eF.inv_comp_eq.2 ((eG.eq_comp_inv.2 (boundaryShiftIso_hom_commutes K Γ hinj τ n)).trans
      (Category.assoc _ _ _))
  have ht : T.app S.X₂ ≫ tG.hom = tF.hom ≫ a :=
    derivedFirstCyclesIso_hom_commutes K Γ hinj hex τ n
  have ht' : a ≫ tG.inv = tF.inv ≫ T.app S.X₂ := by
    symm
    apply (tG.eq_comp_inv).2
    rw [Category.assoc, ht, Iso.inv_hom_id_assoc]
  refine ⟨d, a, T.app S.X₃, ?_, ?_⟩
  · change d ≫ (eG.inv ≫ (Δ.rightDerived (n + 1)).map S.f ≫ tG.hom) =
      (eF.inv ≫ (Γ.rightDerived (n + 1)).map S.f ≫ tF.hom) ≫ a
    simp only [Category.assoc]
    rw [← reassoc_of% he, ← T.naturality_assoc S.f, ht]
  · change a ≫ (tG.inv ≫ (Δ.rightDerived (n + 1)).map S.g) =
      (tF.inv ≫ (Γ.rightDerived (n + 1)).map S.g) ≫ T.app S.X₃
    simp only [Category.assoc]
    rw [reassoc_of% ht', ← T.naturality S.g]

@[simp]
theorem edgeSequenceMap_id (n : ℕ) :
    edgeSequenceMap K Γ hinj hex (𝟙 Γ) n = 𝟙 (edgeSequence K Γ hinj hex n) := by
  ext <;> simp [edgeSequenceMap] <;> rfl

theorem edgeSequenceMap_comp {Δ Θ : C ⥤ D} [Δ.Additive] [Θ.Additive]
    (τ : Γ ⟶ Δ) (σ : Δ ⟶ Θ) (n : ℕ) :
    edgeSequenceMap K Γ hinj hex (τ ≫ σ) n =
      edgeSequenceMap K Γ hinj hex τ n ≫ edgeSequenceMap K Δ hinj hex σ n := by
  ext <;> simp [edgeSequenceMap, NatTrans.rightDerived_comp, homologyMap_comp]

end Langlands.Cohomology.TwoDegreeResolution
