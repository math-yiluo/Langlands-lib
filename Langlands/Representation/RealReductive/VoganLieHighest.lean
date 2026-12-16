import Langlands.Representation.RealReductive.VoganLieSpectrum
import Langlands.Algebra.HarishChandra.MirrorVermaCharacter
import Mathlib.Algebra.Lie.LieTheorem

/-! # Highest weights in locally finite modules -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe q w
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {W : Type w} [AddCommGroup W] [Module ℂ W]
  (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W) {H : LieSubalgebra ℂ Q} (X : H)

/-- Every vector lies in a finite dimensional invariant subspace. -/
def LocallyFinite : Prop :=
  ∀ v : W, ∃ E : Submodule ℂ W, FiniteDimensional ℂ E ∧ v ∈ E ∧
    ∀ x : Q, ∀ w ∈ E, τ x w ∈ E

/-- A nonzero Cartan eigenvector annihilated by the positive root spaces. -/
def IsHighest (μ : Module.Dual ℂ H) (v : W) : Prop :=
  v ≠ 0 ∧ (∀ h : H, τ (h : Q) v = μ h • v) ∧
    ∀ x ∈ positiveRootSubmodule H X, τ x v = 0

theorem eigenvalue_shift (x y : Q) (a b : ℂ) (hy : ⁅x,y⁆ = b • y)
    {v : W} (hv : τ x v = a • v) : τ x (τ y v) = (a+b) • τ y v := by
  have h := DFunLike.congr_fun (τ.map_lie x y) v
  rw [hy,map_smul,LinearMap.smul_apply,Ring.lie_def,LinearMap.sub_apply,
    Module.End.mul_apply,Module.End.mul_apply,hv,map_smul] at h
  rw [add_smul,add_comm]
  exact sub_eq_iff_eq_add.mp h.symm

private theorem finite_highest [FiniteDimensional ℂ W] [Nontrivial W]
    [IsLieAbelian H] : ∃ μ : Module.Dual ℂ H, ∃ v, IsHighest τ X μ v := by
  obtain ⟨a,ha,hmax⟩ := Set.exists_max_image {a : ℂ | (τ X).HasEigenvalue a} Complex.re
    (τ X).finite_hasEigenvalue (Module.End.exists_eigenvalue (τ X))
  let _ : LieRingModule H W := LieRingModule.compLieHom _ (τ.comp H.incl)
  let _ : LieModule ℂ H W := LieModule.compLieHom _ (τ.comp H.incl)
  let E : LieSubmodule ℂ H W :=
    { (τ X).eigenspace a with
      lie_mem := by
        intro h w hw
        change τ h w ∈ (τ X).eigenspace a
        have hx : ⁅(X : Q),(h : Q)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H X h)
        have he := eigenvalue_shift τ X h a 0 (by rw [hx,zero_smul])
          (Module.End.mem_eigenspace_iff.mp hw)
        rw [add_zero] at he
        exact Module.End.mem_eigenspace_iff.mpr he }
  let _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp ha)
  obtain ⟨μ,hμ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable
    (k := ℂ) (L := H) (V := E)
  let _ := hμ
  obtain ⟨w,hw⟩ := exists_ne (0 : LieModule.weightSpace E (μ : H → ℂ))
  let v : W := w.1.1
  refine ⟨μ,v,fun h => hw (Subtype.ext (Subtype.ext h)),?_,?_⟩
  · intro h
    exact congrArg Subtype.val ((LieModule.mem_weightSpace (μ : H → ℂ) w.1).mp w.2 h)
  · let F := (LinearMap.applyₗ (R := ℂ) v).comp τ.toLinearMap
    suffices h : positiveRootSubmodule H X ≤ LinearMap.ker F from fun _ hx => h hx
    refine iSup_le fun α => iSup_le fun hα y hy => ?_
    change τ y v = 0
    by_contra hn
    have hy' : ⁅(X : Q),y⁆ = α X • y := (LieModule.mem_weightSpace _ _).mp hy X
    have h := eigenvalue_shift τ X y a _ hy' (Module.End.mem_eigenspace_iff.mp w.1.2)
    have he := Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h,hn⟩)
    have hm := hmax _ he
    rw [Complex.add_re] at hm
    exact (not_lt_of_ge hm) (lt_add_of_pos_right _ hα)

/-- The representation induced on an invariant subspace. -/
def onStable (E : Submodule ℂ W) (hs : ∀ x : Q, ∀ v ∈ E, τ x v ∈ E) :
    Q →ₗ⁅ℂ⁆ Module.End ℂ E where
  toFun x := (τ x).restrict (fun v hv => hs x v hv)
  map_add' x y := LinearMap.ext fun v => Subtype.ext (by
    change τ (x+y) v.val = τ x v.val + τ y v.val
    rw [map_add,LinearMap.add_apply])
  map_smul' c x := LinearMap.ext fun v => Subtype.ext (by
    change τ (c • x) v.val = c • τ x v.val
    rw [map_smul,LinearMap.smul_apply])
  map_lie' {x y} := LinearMap.ext fun v => Subtype.ext (by
    change τ ⁅x,y⁆ v.val = τ x (τ y v.val) - τ y (τ x v.val)
    rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply])

theorem highest_of_stable [IsLieAbelian H] (hl : LocallyFinite τ) (D : Submodule ℂ W)
    (hd : D ≠ ⊥) (hs : ∀ x : Q, ∀ v ∈ D, τ x v ∈ D) :
    ∃ μ : Module.Dual ℂ H, ∃ v ∈ D, IsHighest τ X μ v := by
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  obtain ⟨E,hE,he,hs'⟩ := hl v
  let F := E ⊓ D
  have hf : ∀ x : Q, ∀ w ∈ F, τ x w ∈ F := fun x w hw => ⟨hs' x w hw.1,hs x w hw.2⟩
  let _ : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le
    (show F ≤ E from inf_le_left)
  let _ : Nontrivial F := ⟨⟨⟨v,he,hv⟩,0,fun h => hv' (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ,w,hw,hm,hp⟩ := finite_highest (onStable τ F hf) X
  refine ⟨μ,w,w.2.2,fun h => hw (Subtype.ext h),?_,?_⟩
  · exact fun h => congrArg Subtype.val (hm h)
  · exact fun x hx => congrArg Subtype.val (hp x hx)

variable [FiniteDimensional ℂ Q] {τ X}

theorem IsHighest.mem_centralSpace (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (B : WeightBasis H) {μ : Module.Dual ℂ H} {v : W} (h : IsHighest τ X μ v) :
    v ∈ centralSpace τ (highestWeightParameterCharacter hC (μ + B.rho X)) := by
  apply (VoganLieResolution.mem_centralSpace τ).mpr
  intro z
  rw [highestWeightParameterCharacter_eq_verma hC hX B,add_sub_cancel_right]
  exact highestWeightVector_center hC hX μ τ v h.2.2 h.2.1 z

end Langlands.RealReductive.VoganLieResolution
