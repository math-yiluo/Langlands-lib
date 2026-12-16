import Langlands.Representation.RealReductive.VoganLieHighest

/-! # Highest weights dominating an eigenvalue in a closed chamber -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe q v
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (π : Q →ₗ⁅ℂ⁆ Module.End ℂ V) {H : LieSubalgebra ℂ Q} {X Y : H}

/-- A Cartan weight occurring in the representation. -/
def HasWeight (μ : Module.Dual ℂ H) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ h : H, π (h : Q) v = μ h • v

variable {π} {μ : Module.Dual ℂ H}

theorem HasWeight.eigenvalue (h : HasWeight π μ) (X : H) : (π X).HasEigenvalue (μ X) := by
  obtain ⟨v,hv,he⟩ := h
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (he X),hv⟩)

section Finite
variable [FiniteDimensional ℂ V] [IsLieAbelian H]

theorem weight_of_eigenvalue {c : ℂ} (hc : (π X).HasEigenvalue c) :
    ∃ μ : Module.Dual ℂ H, HasWeight π μ ∧ μ X = c := by
  let _ : LieRingModule H V := LieRingModule.compLieHom _ (π.comp H.incl)
  let _ : LieModule ℂ H V := LieModule.compLieHom _ (π.comp H.incl)
  let E : LieSubmodule ℂ H V :=
    { (π X).eigenspace c with
      lie_mem := by
        intro h w hw
        change π h w ∈ (π X).eigenspace c
        have hx : ⁅(X : Q),(h : Q)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H X h)
        have he := eigenvalue_shift π X h c 0 (by rw [hx,zero_smul])
          (Module.End.mem_eigenspace_iff.mp hw)
        rw [add_zero] at he
        exact Module.End.mem_eigenspace_iff.mpr he }
  let _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hc)
  obtain ⟨μ,hμ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable
    (k := ℂ) (L := H) (V := E)
  let _ := hμ
  obtain ⟨w,hw⟩ := exists_ne (0 : LieModule.weightSpace E (μ : H → ℂ))
  have hn : w.1.1 ≠ (0 : V) := fun h => hw (Subtype.ext (Subtype.ext h))
  have he (t : H) : π t w.1.1 = μ t • w.1.1 :=
    congrArg Subtype.val ((LieModule.mem_weightSpace (μ : H → ℂ) w.1).mp w.2 t)
  exact ⟨μ,⟨w.1.1,hn,he⟩,smul_left_injective ℂ hn
    ((he X).symm.trans (Module.End.mem_eigenspace_iff.mp w.1.2))⟩

/-- Break ties at the largest real eigenvalue by maximizing the value at
an element whose positive roots are nonnegative on the first element. -/
theorem highest_at_top (B : WeightBasis H)
    (hd : ∀ a, 0 < (B.w a Y).re → 0 ≤ (B.w a X).re)
    {c : ℂ} (hc : (π X).HasEigenvalue c) :
    ∃ μ : Module.Dual ℂ H, (∃ v, IsHighest π Y μ v) ∧
      ∀ z : ℂ, (π X).HasEigenvalue z → z.re ≤ (μ X).re := by
  obtain ⟨a,ha,hmax⟩ := Set.exists_max_image {z : ℂ | (π X).HasEigenvalue z} Complex.re
    (π X).finite_hasEigenvalue ⟨c,hc⟩
  let M := {b | ∃ μ : Module.Dual ℂ H, HasWeight π μ ∧ (μ X).re = a.re ∧ μ Y = b}
  have hM : M.Nonempty := by
    obtain ⟨μ,hμ,rfl⟩ := weight_of_eigenvalue (π := π) (X := X) ha
    exact ⟨_,μ,hμ,rfl,rfl⟩
  have hfin : M.Finite := (π Y).finite_hasEigenvalue.subset (by
    rintro _ ⟨μ,hμ,_,rfl⟩
    exact hμ.eigenvalue Y)
  obtain ⟨_,⟨μ,⟨v,hv,he⟩,hx,rfl⟩,ht⟩ := Set.exists_max_image M Complex.re hfin hM
  refine ⟨μ,⟨v,hv,he,?_⟩,fun z hz => (hmax z hz).trans_eq hx.symm⟩
  let F := (LinearMap.applyₗ (R := ℂ) v).comp π.toLinearMap
  suffices h : positiveRootSubmodule H Y ≤ LinearMap.ker F from fun _ hy => h hy
  refine iSup_le fun α => iSup_le fun hα y hy => ?_
  change π y v = 0
  by_contra hn
  have hy' : y ≠ 0 := fun h => hn (by rw [h,map_zero,LinearMap.zero_apply])
  obtain ⟨i,rfl⟩ := B.exists_index (χ := α) (weightSpace_ne_bot_of_mem hy hy')
  have hw : HasWeight π (μ + B.w i) := ⟨π y v,hn,fun x =>
    eigenvalue_shift π x y (μ x) (B.w i x) ((LieModule.mem_weightSpace _ _).mp hy x) (he x)⟩
  have heq : ((μ + B.w i) X).re = a.re := by
    refine le_antisymm (hmax _ (hw.eigenvalue X)) ?_
    rw [LinearMap.add_apply,Complex.add_re,hx]
    exact le_add_of_nonneg_right (hd i hα)
  have hb := ht _ ⟨_,hw,heq,rfl⟩
  rw [LinearMap.add_apply,Complex.add_re] at hb
  exact (lt_add_of_pos_right _ hα).not_ge hb

end Finite

variable [FiniteDimensional ℂ Q]
local notation "ZQ" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q)

/-- On a central eigenspace in a locally finite representation, any
eigenvalue in the closed chamber is dominated in real part by a highest
weight giving the prescribed central character. -/
theorem central_eigenvalue_le (hl : LocallyFinite π) (hC : IsSplitCartan H)
    (hr : IsRealRegular H Y) (B : WeightBasis H)
    (hd : ∀ a, 0 < (B.w a Y).re → 0 ≤ (B.w a X).re)
    {ψ : ZQ →ₐ[ℂ] ℂ} {v : V} (hz : v ∈ centralSpace π ψ) (hv : v ≠ 0)
    {c : ℂ} (hc : π X v = c • v) :
    ∃ μ : Module.Dual ℂ H, c.re ≤ (μ X).re ∧
      highestWeightParameterCharacter hC (μ + B.rho Y) = ψ := by
  let _ := hC.isLieAbelian
  obtain ⟨E,hE,he,hs⟩ := hl v
  let D := E ⊓ centralSpace π ψ
  have hD : ∀ x : Q, ∀ w ∈ D, π x w ∈ D := fun x w hw =>
    ⟨hs x w hw.1,centralSpace_stable π hw.2 x⟩
  let _ : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le (show D ≤ E from inf_le_left)
  have ha : (onStable π D hD X).HasEigenvalue c :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨v,he,hz⟩ : D))
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext hc),
        fun h => hv (congrArg Subtype.val h)⟩)
  obtain ⟨μ,⟨w,hw⟩,hm⟩ := highest_at_top B hd ha
  have hw' : IsHighest π Y μ w.val :=
    ⟨fun h => hw.1 (Subtype.ext h),fun t => congrArg Subtype.val (hw.2.1 t),
      fun y hy => congrArg Subtype.val (hw.2.2 y hy)⟩
  refine ⟨μ,hm _ ha,AlgHom.ext fun z => smul_left_injective ℂ hw'.1 ?_⟩
  exact ((mem_centralSpace _).mp (hw'.mem_centralSpace hC hr B) z).symm.trans
    ((mem_centralSpace _).mp w.property.2 z)

end Langlands.RealReductive.VoganLieResolution
