import Langlands.AbelianScheme.ArtinianHodgeClosedForms
import Langlands.AbelianScheme.ArtinianHodgeMorphismLifting
import Langlands.AlgebraicGeometry.AffineCechDeRhamClosedFormCoordinates

/-! # Global relative differentials and the first Hodge step -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)
open Langlands.AlgebraicGeometry.LinearSystem
open Langlands.Scheme Langlands.Scheme.Modules Langlands.SchemeModule

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] (A : AbelianScheme (Spec (CommRingCat.of R)))

/-- Global relative differentials with their module structure over the affine base. -/
def RelativeOneFormSections : Type u := Γ(relativeDifferentials A.X.hom, ⊤)

instance : AddCommGroup (RelativeOneFormSections A) :=
  inferInstanceAs (AddCommGroup Γ(relativeDifferentials A.X.hom, ⊤))

instance : Module R (RelativeOneFormSections A) :=
  Module.compHom Γ(relativeDifferentials A.X.hom, ⊤)
    (show R →+* Γ(A.X.left, ⊤) from algebraMap R (sectionRing A.X.hom ⊤))

variable (U : Scheme.AffineOpenCover.{u} A.X.left)

/-- Restriction of global differentials to the affine charts of the Čech complex. -/
def globalOneFormCochain : RelativeOneFormSections A →ₗ[R] Cochains U (oneForms A.X.hom) 0 where
  toFun x σ :=
    (oneFormsSectionsEquiv A.X.hom _ (isAffineOpen_inter A.X.hom U σ)).symm
      (sectionRes (relativeDifferentials A.X.hom) x _)
  map_add' x y := by
    funext σ
    change (oneFormsSectionsEquiv A.X.hom _ (isAffineOpen_inter A.X.hom U σ)).symm
        ((relativeDifferentials A.X.hom).presheaf.map (homOfLE le_top).op (x + y)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r x := by
    funext σ
    let W := inter (coverOpens U) σ
    let E := oneFormsSectionsEquiv A.X.hom W (isAffineOpen_inter A.X.hom U σ)
    let j := homOfLE (le_top : W ≤ ⊤)
    let Ω := relativeDifferentials A.X.hom
    have hr : A.X.left.presheaf.map j.op (algebraMap R (sectionRing A.X.hom ⊤) r) =
        algebraMap R (sectionRing A.X.hom W) r :=
      ((sectionAlgebras A.X.hom).map j.op).hom.commutes r
    let c : Γ(A.X.left, ⊤) := algebraMap R (sectionRing A.X.hom ⊤) r
    let x' : Γ(Ω, ⊤) := x
    have hs := PresheafOfModules.map_smul Ω.val j.op c x'
    have h : Ω.presheaf.map j.op (c • x') =
        A.X.left.presheaf.map j.op c • Ω.presheaf.map j.op x' := hs
    let : Module (sectionRing A.X.hom W) Γ(Ω, W) :=
      inferInstanceAs (Module Γ(A.X.left, W) Γ(Ω, W))
    let c' : sectionRing A.X.hom W := algebraMap R (sectionRing A.X.hom W) r
    have h' : Ω.presheaf.map j.op (c • x') = c' • Ω.presheaf.map j.op x' :=
      h.trans (congrArg (fun y : Γ(A.X.left, W) => y • Ω.presheaf.map j.op x') hr)
    change E.symm (Ω.presheaf.map j.op (c • x')) =
      c' • E.symm (Ω.presheaf.map j.op x')
    exact (congrArg E.symm h').trans (E.symm.map_smul c' _)

@[simp] theorem oneFormsSectionsEquiv_globalOneFormCochain (x : RelativeOneFormSections A)
    (σ : Fin 1 → U.I₀) :
    oneFormsSectionsEquiv A.X.hom _ (isAffineOpen_inter A.X.hom U σ)
        (globalOneFormCochain A U x σ) =
      sectionRes (relativeDifferentials A.X.hom) x _ :=
  LinearEquiv.apply_symm_apply _ _

section GlobalBasis

variable {ι : Type u} [Fintype ι]
  (E : SheafOfModules.free (R := A.X.left.ringCatSheaf) ι ≅ relativeDifferentials A.X.hom)

private def globalOneFormBasis [IsIso A.X.hom.appTop] : Module.Basis ι R (RelativeOneFormSections A) := by
  let e := ((Scheme.ΓSpecIso (CommRingCat.of R)).symm ≪≫ asIso A.X.hom.appTop).commRingCatIsoToRingEquiv
  let : Module Γ(A.X.left, ⊤) (RelativeOneFormSections A) :=
    inferInstanceAs (Module Γ(A.X.left, ⊤) Γ(relativeDifferentials A.X.hom, ⊤))
  let b : Module.Basis ι Γ(A.X.left, ⊤) (RelativeOneFormSections A) := globalSectionBasis E ⊤
  exact b.mapCoeffs e.symm (fun r x => by
    let s : Γ(A.X.left, ⊤) := algebraMap R (sectionRing A.X.hom ⊤) (e.symm r)
    have hs : s = r := by
      change (A.X.hom.appLE ⊤ ⊤ le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (e.symm r)) = r
      rw [show A.X.hom.appLE ⊤ ⊤ le_top = A.X.hom.appTop from Scheme.Hom.appLE_eq_app _]
      exact e.apply_symm_apply r
    change s • x = r • x
    rw [hs])

private theorem globalOneFormBasis_apply [IsIso A.X.hom.appTop] (i : ι) :
    globalOneFormBasis A E i = frameSection E i := by
  let : Module Γ(A.X.left, ⊤) (RelativeOneFormSections A) :=
    inferInstanceAs (Module Γ(A.X.left, ⊤) Γ(relativeDifferentials A.X.hom, ⊤))
  unfold globalOneFormBasis
  rw [Module.Basis.mapCoeffs_apply]
  exact globalSectionBasis_apply E ⊤ i

private theorem globalOneFormCochain_frame (i : ι) (σ : Fin 1 → U.I₀) :
    globalOneFormCochain A U (frameSection E i) σ = tupleBasisOfFrame A.X.hom U E σ i := by
  let W := inter (coverOpens U) σ
  apply (oneFormsSectionsEquiv A.X.hom W (isAffineOpen_inter A.X.hom U σ)).injective
  rw [oneFormsSectionsEquiv_globalOneFormCochain, tupleBasisOfFrame,
    oneFormsSectionsEquiv_hodgeOneBasis]
  exact (SheafOfModules.sectionsMap E.hom (SheafOfModules.freeSection i)).property
    (homOfLE (le_top : W ≤ ⊤)).op

end GlobalBasis

variable [IsLocalRing R] [Algebra ℚ R]

private theorem exists_globalClosedFormsEquiv :
    ∃ e : RelativeOneFormSections A ≃ₗ[R] closedForms A.X.hom U,
      ∀ x, (e x).val = globalOneFormCochain A U x := by
  let : IsIso A.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  obtain ⟨ι, hι, E, hE⟩ := exists_hodgeFrame_closed A U
  let := hι
  let b := globalOneFormBasis A E
  let C := closedFormBasisOfFrame A.X.hom U E hE
  let e := b.equiv C.baseRingBasis (Equiv.refl ι)
  refine ⟨e, fun x => ?_⟩
  have h : (closedForms A.X.hom U).subtype.comp e.toLinearMap = globalOneFormCochain A U := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, Module.Basis.equiv_apply,
      Equiv.refl_apply, ClosedFormBasis.baseRingBasis_apply]
    change (C.forms i).val = globalOneFormCochain A U (globalOneFormBasis A E i)
    rw [globalOneFormBasis_apply]
    exact funext fun σ => (globalOneFormCochain_frame A U E i σ).symm
  exact LinearMap.congr_fun h x

/-- Compatible closed forms on an affine cover are the restrictions of the
global relative one-forms. -/
def globalClosedFormsEquiv : RelativeOneFormSections A ≃ₗ[R] closedForms A.X.hom U :=
  Classical.choose (exists_globalClosedFormsEquiv A U)

theorem globalClosedFormsEquiv_val (x : RelativeOneFormSections A) :
    (globalClosedFormsEquiv A U x).val = globalOneFormCochain A U x :=
  Classical.choose_spec (exists_globalClosedFormsEquiv A U) x

variable [Finite U.I₀]

/-- Passing to cohomology identifies global relative differentials with the
first Hodge step on a finite affine cover. -/
def globalHodgeEquiv : RelativeOneFormSections A ≃ₗ[R] hodgeF1 A.X.hom U :=
  (globalClosedFormsEquiv A U).trans
    (LinearEquiv.ofInjective (closedFormClass A.X.hom U) (closedFormClass_injective A U))

theorem globalHodgeEquiv_val (x : RelativeOneFormSections A) :
    (globalHodgeEquiv A U x).val = closedFormClass A.X.hom U (globalClosedFormsEquiv A U x) := rfl

variable {A} {B : AbelianScheme (Spec (CommRingCat.of R))}
  (V : Scheme.AffineOpenCover.{u} B.X.left) [Finite V.I₀] (a : A ⟶ B)

/-- The actual pullback of a global relative one-form. -/
def globalOneFormPullback (ω : RelativeOneFormSections B) : RelativeOneFormSections A :=
  (relativeDifferentialsMap (hom a) (groupHom a).hom.hom.w).app ⊤
    (pullbackSection (hom a) (relativeDifferentials B.X.hom) ω)

variable (α : U.I₀ → V.I₀) (hα : ∀ i, coverOpens U i ≤ hom a ⁻¹ᵁ coverOpens V (α i))

omit [Finite U.I₀] [Finite V.I₀] in
private theorem globalClosedFormsEquiv_pullback (ω : RelativeOneFormSections B) :
    closedFormsPullback (hom a) (groupHom a).hom.hom.w α hα (globalClosedFormsEquiv B V ω) =
      globalClosedFormsEquiv A U (globalOneFormPullback a ω) := by
  apply Subtype.ext
  funext σ
  let W := inter (coverOpens U) σ
  let Z := inter (coverOpens V) (α ∘ σ)
  let γ := hom a
  let Ω := relativeDifferentials B.X.hom
  let ω' := pullbackSection γ Ω ω
  let f := relativeDifferentialsMap γ (groupHom a).hom.hom.w
  let h := Langlands.Cohomology.Cech.inter_le_preimage γ hα σ
  change pullOneForms γ (groupHom a).hom.hom.w α hα 0 (globalClosedFormsEquiv B V ω).val σ =
    (globalClosedFormsEquiv A U (globalOneFormPullback a ω)).val σ
  rw [globalClosedFormsEquiv_val, globalClosedFormsEquiv_val, pullOneForms_apply]
  apply (oneFormsSectionsEquiv A.X.hom W (isAffineOpen_inter A.X.hom U σ)).injective
  rw [oneFormsSectionsEquiv_pullback γ (groupHom a).hom.hom.w
    (isAffineOpen_inter B.X.hom V (α ∘ σ)) (isAffineOpen_inter A.X.hom U σ) h,
    oneFormsSectionsEquiv_globalOneFormCochain, oneFormsSectionsEquiv_globalOneFormCochain]
  change f.app W (sectionPullbackLE γ Ω h (sectionRes Ω ω Z)) =
    sectionRes (relativeDifferentials A.X.hom) (f.app ⊤ ω') W
  rw [sectionPullbackLE, show sectionPullback γ Ω Z (sectionRes Ω ω Z) =
      sectionRes ((Scheme.Modules.pullback γ).obj Ω) ω' (γ ⁻¹ᵁ Z)
      from (pullbackSection_restrict γ Ω ω Z).symm, sectionRes_res]
  exact PresheafOfModules.naturality_apply f.val (homOfLE (le_top : W ≤ ⊤)).op ω'

/-- The cohomological Hodge step comparison is natural on compatible covers
for an actual abelian homomorphism. -/
theorem globalHodgeEquiv_pullback (ω : RelativeOneFormSections B) :
    schemePullbackH1 (hom a) (groupHom a).hom.hom.w α hα (globalHodgeEquiv B V ω).val =
      (globalHodgeEquiv A U (globalOneFormPullback a ω)).val := by
  rw [globalHodgeEquiv_val, globalHodgeEquiv_val, schemePullbackH1_closedFormClass,
    globalClosedFormsEquiv_pullback U V a α hα]

end Langlands.AbelianScheme
