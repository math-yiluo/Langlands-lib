import Langlands.AbelianScheme.ArtinianHodgeGlobalForms
import Langlands.AlgebraicGeometry.ModuleDualLocalFree
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Evaluation of relative one-forms at the identity -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.LinearSystem
open Langlands.Scheme Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.Modules.CechResolution (comp_app_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] (A : AbelianScheme (Spec (CommRingCat.of R)))

local notation "S" => Spec (CommRingCat.of R)
local notation "cot" => GroupScheme.cotangentAtIdentity A.toGrp
local notation "e" => GroupScheme.identitySection A.toGrp
local notation "Ω" => relativeDifferentials A.X.hom

/-- The global sections of the identity cotangent sheaf, with the scalar
action through the affine global functions isomorphism. -/
def AffineCotangentSections : Type u := Γ(cot, ⊤)

instance : AddCommGroup (AffineCotangentSections A) :=
  inferInstanceAs (AddCommGroup Γ(cot, ⊤))

instance : Module R (AffineCotangentSections A) :=
  Module.compHom Γ(cot, ⊤) (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

private theorem identitySection_appTop_comp :
    A.X.hom.appTop ≫ (e).appTop = 𝟙 Γ(S, ⊤) := by
  have h := congrArg Scheme.Hom.appTop (GroupScheme.identitySection_comp A.toGrp)
  rwa [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h

/-- Evaluation at the identity of a global relative one-form. -/
def globalOneFormsAtIdentity : RelativeOneFormSections A →ₗ[R] AffineCotangentSections A where
  toFun := pullbackSection e Ω
  map_add' := pullbackSection_add Ω e
  map_smul' r x := by
    let c : Γ(A.X.left, ⊤) := algebraMap R (sectionRing A.X.hom ⊤) r
    let v := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r
    have hc : c = A.X.hom.appTop v := by
      change (A.X.hom.appLE ⊤ ⊤ le_top).hom v = _
      rw [show A.X.hom.appLE ⊤ ⊤ le_top = A.X.hom.appTop from Scheme.Hom.appLE_eq_app _]
    let x' : Γ(Ω, ⊤) := x
    change pullbackSection e Ω (c • x') = v • pullbackSection e Ω x'
    rw [pullbackSection_smul, hc]
    exact congrArg (· • pullbackSection e Ω x')
      (ConcreteCategory.congr_hom (identitySection_appTop_comp A) v)

private theorem identitySection_appTop_bijective : Function.Bijective (e).appTop.hom := by
  let : IsIso A.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  have h : (e).appTop = inv A.X.hom.appTop :=
    (cancel_epi A.X.hom.appTop).mp ((identitySection_appTop_comp A).trans (IsIso.hom_inv_id _).symm)
  let : IsIso (e).appTop := h ▸ inferInstance
  exact ConcreteCategory.bijective_of_isIso (e).appTop

variable [IsLocalRing R]

private theorem globalOneFormsAtIdentity_bijective : Function.Bijective (globalOneFormsAtIdentity A) := by
  obtain ⟨ι, _, ⟨E⟩⟩ := exists_finiteFreeRelativeDifferentials A
  let : Fintype ι := Fintype.ofFinite ι
  let b := globalSectionBasis E ⊤
  let b' := globalSectionBasis (globalFreePullbackIso e E) ((e) ⁻¹ᵁ ⊤)
  let p := sectionPullback e Ω ⊤
  have hc (x : Γ(Ω, ⊤)) (i : ι) :
      b'.equivFun (p x) i = (e).appTop (b.equivFun x i) :=
    basis_coordinates_map p b b' (sectionPullback_globalSectionBasis e E ⊤) x i
  have hs : ∀ x : RelativeOneFormSections A, (globalOneFormsAtIdentity A x : Γ(cot, ⊤)) = p x :=
    fun x => pullbackSection_eq_sectionPullback e Ω x
  have h := identitySection_appTop_bijective A
  constructor
  · intro x y he
    apply b.equivFun.injective
    funext i
    apply h.1
    rw [← hc x i, ← hc y i, ← hs x, ← hs y, he]
  · intro y
    choose r hr using fun i : ι => h.2 (b'.equivFun y i)
    refine ⟨b.equivFun.symm r, ?_⟩
    rw [hs]
    apply b'.equivFun.injective
    funext i
    rw [hc, b.equivFun.apply_symm_apply]
    exact hr i

/-- For an abelian scheme over a local affine base, the evaluation at the
identity identifies global relative forms with cotangent sections. -/
def globalOneFormsCotangentEquiv : RelativeOneFormSections A ≃ₗ[R] AffineCotangentSections A :=
  LinearEquiv.ofBijective (globalOneFormsAtIdentity A) (globalOneFormsAtIdentity_bijective A)

section Naturality

omit [IsLocalRing R] in
/-- Evaluation at the identity intertwines pullback of a global one-form
and the cotangent map of the homomorphism. -/
theorem globalOneFormsAtIdentity_pullback {B : AbelianScheme S} (a : A ⟶ B)
    (ω : RelativeOneFormSections B) :
    (globalOneFormsAtIdentity A (globalOneFormPullback a ω) : Γ(cot, ⊤)) =
      (GroupScheme.cotangentMap (groupHom a)).app ⊤ (globalOneFormsAtIdentity B ω) := by
  let ν := groupHom a
  let f := hom a
  let ΩB := relativeDifferentials B.X.hom
  let c := (GroupScheme.identityPullbackIso ν).app ΩB
  let z := pullbackSection e ((Scheme.Modules.pullback f).obj ΩB) (pullbackSection f ΩB ω)
  have h := Langlands.AlgebraicGeometry.RelativeProjectiveSpace.pullbackSection_comp_eq
    e f (GroupScheme.identitySection_naturality ν) ΩB ω
  have h' : c.hom.app ⊤ (pullbackSection (GroupScheme.identitySection B.toGrp) ΩB ω) = z := by
    change c.inv.app ⊤ z = _ at h
    rw [← h, ← comp_app_apply, c.inv_hom_id]
    rfl
  change pullbackSection e Ω
      ((relativeDifferentialsMap f ν.hom.hom.w).app ⊤ (pullbackSection f ΩB ω)) = _
  rw [pullbackSection_eq_sectionPullback, sectionPullback_naturality, ← pullbackSection_eq_sectionPullback]
  change ((Scheme.Modules.pullback e).map (relativeDifferentialsMap f ν.hom.hom.w)).app ⊤ z = _
  rw [← h']
  rfl

end Naturality

private theorem dualFrame_eval {X : Scheme.{u}} {M : X.Modules} {ι : Type u} [Fintype ι]
    [DecidableEq ι] {U : X.Opens}
    (E : SheafOfModules.free (R := X.ringCatSheaf.over U) ι ≅ M.over U)
    (W : Over U) (i j : ι) :
    dualEval M W.left (localSectionBasis (dualLocalFreeIso E) W i)
      (localSectionBasis E W j) = if j = i then 1 else 0 := by
  have h : localSectionBasis (dualLocalFreeIso E) W i =
      LocalHom.restrict W.hom (localBasisCoordinate E i) := by
    rw [localSectionBasis_apply]
    change (((dual M).over U).freeHomEquiv (dualLocalFreeIso E).hom i).val (op W) = _
    rw [SheafOfModules.freeHomEquiv_apply]
    exact dualLocalFreeIso_basis E i W
  rw [h, localSectionBasis_apply]
  change LocalHom.app (LocalHom.restrict W.hom (localBasisCoordinate E i))
    (𝟙 W.left) ((localBasisSection E j).val (op W)) = _
  rw [LocalHom.restrict_app, Category.id_comp]
  by_cases h : j = i <;> simpa only [h, if_true, if_false] using localBasisCoordinate_basis E i j W

private theorem affineCotangentToLieDual_bijective :
    Function.Bijective ((dualEval cot (⊤ : (S).Opens)).flip) := by
  classical
  obtain ⟨ι, _, ⟨F⟩⟩ := exists_finiteFreeCotangentAtIdentity A
  let : Fintype ι := Fintype.ofFinite ι
  let E := globalFreeOverIso F ⊤
  let W : Over (⊤ : (S).Opens) := Over.mk (𝟙 _)
  let b := localSectionBasis E W
  let b' := localSectionBasis (dualLocalFreeIso E) W
  let a := b.equiv b'.dualBasis (Equiv.refl ι)
  have h : (dualEval cot (⊤ : (S).Opens)).flip = a.toLinearMap := by
    apply b.ext
    intro i
    apply b'.ext
    intro j
    change dualEval cot W.left (b' j) (b i) = a (b i) (b' j)
    rw [show a (b i) = b'.dualBasis i from b.equiv_apply _ _ _,
      Module.Basis.dualBasis_apply_self, dualFrame_eval E W j i]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h]
  exact a.bijective

/-- The cotangent sections represent the dual of the global Lie sections
over the ring of global functions on the local affine base. -/
def affineCotangentLieDualEquiv : Γ(cot, ⊤) ≃ₗ[Γ(S, ⊤)] Module.Dual Γ(S, ⊤) Γ(A.Lie, ⊤) :=
  LinearEquiv.ofBijective ((dualEval cot (⊤ : (S).Opens)).flip) (affineCotangentToLieDual_bijective A)

end Langlands.AbelianScheme
