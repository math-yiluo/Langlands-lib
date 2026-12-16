import Langlands.Representation.RealReductive.VoganLieCentral
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Algebra.DirectSum.Module

/-! # Detecting a central character by nonzero cohomology -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe q w u v i a
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q]
  {W : Type w} [AddCommGroup W] [Module ℂ W]
  (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W)
local notation "ZQ" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q)

/-- The simultaneous eigenspace for a prescribed list of central eigenvalues. -/
def centralSpace (c : ZQ → ℂ) : Submodule ℂ W :=
  ⨅ z : ZQ, (lift ℂ τ z.val).eigenspace (c z)

theorem mem_centralSpace {c : ZQ → ℂ} {v : W} :
    v ∈ centralSpace τ c ↔ ∀ z : ZQ, lift ℂ τ z.val v = c z • v := by
  simp only [centralSpace,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]

theorem centralSpace_independent : iSupIndep (centralSpace τ) := by
  let f : ZQ → Module.End ℂ W := fun z => lift ℂ τ z.val
  have h (a b : ZQ) : Commute (f b) (f a) := by
    show lift ℂ τ b.val * lift ℂ τ a.val = lift ℂ τ a.val * lift ℂ τ b.val
    rw [← map_mul,← map_mul,Subalgebra.mem_center_iff.mp a.property b.val]
  apply (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun a b => Module.End.mapsTo_maxGenEigenspace_of_comm (h a b))).mono
  intro c
  exact iInf_mono fun _ => Module.End.eigenspace_le_maxGenEigenspace

theorem centralSpace_stable {c : ZQ → ℂ} {v : W} (hv : v ∈ centralSpace τ c) (x : Q) :
    τ x v ∈ centralSpace τ c := by
  rw [mem_centralSpace] at hv ⊢
  intro z
  rw [← map_smul,← hv z,← lift_ι_apply ℂ τ x,← Module.End.mul_apply,← Module.End.mul_apply,
    ← map_mul,← map_mul,Subalgebra.mem_center_iff.mp z.property (ι ℂ x)]

private theorem exists_coordinates {J : Type a} (E : J → Submodule ℂ W) (hi : iSupIndep E)
    (ht : iSup E = ⊤) :
    ∃ s : W →ₗ[ℂ] (J →₀ W), ∀ b, ∀ v ∈ E b, s v = Finsupp.single b v := by
  classical
  have hb := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  let t := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hb
  let g : ∀ b, E b →ₗ[ℂ] (J →₀ W) := fun b => (Finsupp.lsingle b).comp (E b).subtype
  refine ⟨(DirectSum.toModule ℂ J (J →₀ W) g).comp t.symm.toLinearMap,?_⟩
  intro b v hv
  have he : t.symm v = DirectSum.lof ℂ J (fun i => ↥(E i)) b ⟨v,hv⟩ := by
    apply t.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_lof E b ⟨v,hv⟩).symm
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,he,DirectSum.toModule_lof]
  rfl

/-- For a module spanned by joint eigenvectors, choose an operator acting as
one on each joint eigenspace. These choices give an equivariant section. -/
theorem section_of_centralSpace (ht : iSup (centralSpace τ) = ⊤)
    (z : (ZQ → ℂ) → ZQ) (hz : ∀ c, ∀ v ∈ centralSpace τ c, lift ℂ τ (z c).val v = v) :
    Nonempty (CentralSection τ z) := by
  obtain ⟨s,hs⟩ := exists_coordinates _ (centralSpace_independent τ) ht
  refine ⟨⟨s,?_,?_⟩⟩
  · intro x v
    have hv : v ∈ iSup (centralSpace τ) := ht.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun y => s (τ x y) = diagonal τ _ x (s y)) _ hv ?_ ?_ ?_
    · intro c v hv
      rw [hs c _ (centralSpace_stable τ hv x),hs c _ hv]
      exact (Finsupp.mapRange_single (hf := map_zero (τ x))).symm
    · simp only [map_zero]
    · intro u v hu hv
      simp only [map_add,hu,hv]
  · intro v
    have hv : v ∈ iSup (centralSpace τ) := ht.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun y => centralSum τ z (s y) = y) _ hv ?_ ?_ ?_
    · intro c v hv
      rw [hs c _ hv,centralSum_single,hz c v hv]
    · simp only [map_zero]
    · intro u v hu hv
      simp only [map_add,hu,hv]

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I) (j : Q →ₗ⁅ℂ⁆ L)
  {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}

/-- Nonvanishing forces a central character in the module to vanish on
all central elements annihilated by the scalar covariants. -/
theorem centralSpace_of_not_acyclic [FiniteDimensional ℂ L] [FiniteDimensional ℂ Q]
    (hi : Function.Injective j) (ha : A ≤ j.range)
    (ht : iSup (centralSpace (π.comp j)) = ⊤) (hc : ¬ C.Acyclic A χ) :
    ∃ c : ZQ → ℂ, centralSpace (π.comp j) c ≠ ⊥ ∧
      ∀ z : ZQ, KilledByCovariants j A χ z.val → c z = 0 := by
  classical
  by_contra! h
  apply hc
  let τ := π.comp j
  have aux (c : ZQ → ℂ) : ∃ z : ZQ, KilledByCovariants j A χ z.val ∧
      ∀ v ∈ centralSpace τ c, lift ℂ τ z.val v = v := by
    by_cases h0 : centralSpace τ c = ⊥
    · refine ⟨0,fun f _ => map_zero f,?_⟩
      intro v hv
      rw [h0,Submodule.mem_bot] at hv
      rw [hv,map_zero]
    obtain ⟨z,hz,hc⟩ := h c h0
    refine ⟨(c z)⁻¹ • z,?_,?_⟩
    · intro f hf
      change f ((c z)⁻¹ • z.val) = 0
      rw [map_smul,hz f hf,smul_zero]
    · intro v hv
      change lift ℂ τ ((c z)⁻¹ • z.val) v = v
      rw [map_smul,LinearMap.smul_apply,(mem_centralSpace τ).mp hv z,inv_smul_smul₀ hc]
  choose z hz he using aux
  obtain ⟨S⟩ := section_of_centralSpace τ ht z he
  exact C.acyclic_of_center z j hi ha S hz

end Langlands.RealReductive.VoganLieResolution
