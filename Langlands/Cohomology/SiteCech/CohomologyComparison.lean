import Langlands.Cohomology.ComplexDerivedComparison
import Langlands.Cohomology.SiteCech.InjectiveCoefficients
import Langlands.Cohomology.SiteCech.LocalCechExactness
import Mathlib.Algebra.Homology.SingleHomology

/-! # The sheaf cohomology computed by an acyclic Čech cover -/

noncomputable section

universe u v w w'

open CategoryTheory CategoryTheory.Limits Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.SiteCech

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) (R : Type w) [CommRing R]
variable [HasSheafify J (ModuleCat.{w} R)]
variable (f : Arrow (Cᵒᵖ ⥤ Type w))

set_option quotPrecheck false
set_option hygiene false in
local notation "A" => Sheaf J (ModuleCat.{w} R)
set_option hygiene false in
local notation "B" => ModuleCat.{max u w} R
set_option hygiene false in
local notation "P" => freeCechChainComplex J R f
set_option hygiene false in
local notation "ε" => freeCechAugmentation J R f
set_option hygiene false in
local notation "T" => (freeSheafFunctor J R).obj f.right
set_option hygiene false in
local notation "Cech" => cochainComplexFunctor J R f

instance : (Cech).Additive where
  map_add {F G g h} := by
    ext n x
    let y : (P).X n ⟶ F := x
    change y ≫ (g + h) = y ≫ g + y ≫ h
    exact Preadditive.comp_add _ _ _ _ _ _

instance (j : ℕ) : PreservesFiniteLimits (ComplexDerivedComparison.term Cech j) := by
  let F := (linearCoyoneda R A).obj (op ((P).X j))
  change PreservesFiniteLimits F
  have : PreservesLimits (F ⋙ forget B) := inferInstanceAs
    (PreservesLimits (coyoneda.obj (op ((P).X j))))
  exact preservesFiniteLimits_of_reflects_of_preserves F (forget B)

/-- The linear Hom functor from the free sheaf of the base of the cover. -/
abbrev targetHom : A ⥤ B := (linearCoyoneda R A).obj (op T)

private theorem augmentation_zero : (P).d 1 0 ≫ (ε).f 0 = 0 := by
  rw [← (ε).comm]
  simp

variable [QuasiIso ε]

private def augmentationCokernel :
    IsColimit (CokernelCofork.ofπ ((ε).f 0) (augmentation_zero J R f)) := by
  let e := (P).isoHomologyι₀.symm ≪≫ asIso (HomologicalComplex.homologyMap ε 0) ≪≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 T) ≪≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 T).symm
  have h : (P).pOpcycles 0 ≫ e.hom = (ε).f 0 := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom]
    rw [← HomologicalComplex.homologyι_singleObjOpcyclesSelfIso_inv_assoc,
      HomologicalComplex.homologyι_naturality_assoc]
    simp
  exact IsColimit.ofIsoColimit ((P).opcyclesIsCokernel 1 0 (by simp)) (Cofork.ext e h)

private abbrev cech (F : A) := (Cech).obj F

omit [QuasiIso ε] in
private theorem cech_d_apply (F : A) (g : (P).X 0 ⟶ F) :
    (cech J R f F).d 0 1 g = (P).d 1 0 ≫ g := by
  have h := (cochainComplexIsoLinearYoneda R J f F).hom.comm 0 1
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h).symm g

private def augmentationToCochains (F : A) : (targetHom J R f).obj F ⟶ (cech J R f F).X 0 :=
  ModuleCat.ofHom (Linear.leftComp R F ((ε).f 0))

omit [QuasiIso ε] in
private theorem augmentationToCochains_d (F : A) :
    augmentationToCochains J R f F ≫ (cech J R f F).d 0 1 = 0 := by
  ext g
  change (cech J R f F).d 0 1 ((ε).f 0 ≫ g) = 0
  rw [cech_d_apply, ← Category.assoc, augmentation_zero, zero_comp]

private def augmentationToCycles (F : A) : (targetHom J R f).obj F ⟶ (cech J R f F).cycles 0 :=
  (cech J R f F).liftCycles (augmentationToCochains J R f F) 1 (by simp)
    (augmentationToCochains_d J R f F)

omit [QuasiIso ε] in
@[reassoc]
private theorem augmentationToCycles_i (F : A) :
    augmentationToCycles J R f F ≫ (cech J R f F).iCycles 0 = augmentationToCochains J R f F :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

private instance (F : A) : IsIso (augmentationToCycles J R f F) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have hι : Function.Injective ((cech J R f F).iCycles 0) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hπ : Epi ((ε).f 0) := epi_of_isColimit_cofork (augmentationCokernel J R f)
  have fac (g : T ⟶ F) : (cech J R f F).iCycles 0 (augmentationToCycles J R f F g) = (ε).f 0 ≫ g :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (augmentationToCycles_i J R f F)) g
  constructor
  · intro g g' h
    apply (cancel_epi ((ε).f 0)).1
    rw [← fac, h, fac]
  · intro x
    let g : (P).X 0 ⟶ F := (cech J R f F).iCycles 0 x
    have hg : (P).d 1 0 ≫ g = 0 := by
      rw [← cech_d_apply]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((cech J R f F).iCycles_d 0 1)) x
    refine ⟨(augmentationCokernel J R f).desc (CokernelCofork.ofπ g hg), hι ?_⟩
    rw [fac]
    exact Cofork.IsColimit.π_desc (augmentationCokernel J R f)

/-- In degree zero the cohomology of the actual Čech complex is the linear Hom
functor from the free sheaf of the base of the cover. -/
def cohomologyZeroIsoTargetHom : cohomologyFunctor J R f 0 ≅ targetHom J R f := by
  refine (NatIso.ofComponents (fun F => asIso (augmentationToCycles J R f F) ≪≫
    (cech J R f F).isoHomologyπ₀) ?_).symm
  intro F G g
  change _ ≫ (augmentationToCycles J R f G ≫ (cech J R f G).homologyπ 0) =
    augmentationToCycles J R f F ≫ (cech J R f F).homologyπ 0 ≫ HomologicalComplex.homologyMap ((Cech).map g) 0
  have key : (targetHom J R f).map g ≫ augmentationToCycles J R f G =
      augmentationToCycles J R f F ≫ HomologicalComplex.cyclesMap ((Cech).map g) 0 := by
    rw [← cancel_mono ((cech J R f G).iCycles 0)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i, augmentationToCycles_i,
      augmentationToCycles_i_assoc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Category.assoc ((ε).f 0) (show T ⟶ F from x) g).symm
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc, key]

variable [EnoughInjectives A] [HasDerivedCategory.{w'} A] [HasDerivedCategory B]

/-- Čech cohomology agrees naturally with the right-derived linear Hom from the
free sheaf of the base on the full subcategory of term-acyclic coefficients. -/
def cohomologyIsoDerivedTargetHom (n : ℕ) :
    (ComplexDerivedComparison.TermAcyclic Cech).ι ⋙ cohomologyFunctor J R f n ≅
      (ComplexDerivedComparison.TermAcyclic Cech).ι ⋙ (targetHom J R f).rightDerived n := by
  have : PreservesFiniteLimits (targetHom J R f) := by
    have : PreservesLimits (targetHom J R f ⋙ forget B) := inferInstanceAs
      (PreservesLimits (coyoneda.obj (op T)))
    exact preservesFiniteLimits_of_reflects_of_preserves (targetHom J R f) (forget B)
  exact ComplexDerivedComparison.comparisonNatIso Cech (targetHom J R f)
    (cohomologyZeroIsoTargetHom J R f ≪≫ (targetHom J R f).rightDerivedZeroIsoSelf.symm)
    (fun I _ n => isZero_cohomologyFunctor_obj_of_injective R J f I n) n

end Langlands.Cohomology.SiteCech
