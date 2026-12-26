import Langlands.Stabilization.Local.Weighted.Expansions.OrbitalExpansion
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.CorrectionExpansionProof
import Langlands.Stabilization.Local.Weighted.Expansions.CoordinateExpansionProof

/-! # The signed tensor expansion on the full geometric fibre -/

noncomputable section
open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions
namespace OrbitalRows

/-- The germ of a class sum lies in the space of germs of its lattice class. -/
private lemma classGerm_mem (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
    (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) (b : Finset (I → ℤ) → ℝ) :
    germ F I (classSum F S n J b) ∈ U F S n J :=
  ⟨_, classSum_mem F S n J b, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L : Submodule ℝ E}

/-- The roots vanishing on a Levi space `L` above `a` form a root set with Levi
space `a` and central space `L`. -/
private lemma cut (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a) :
    let T := R.filter fun β => restrictedRoot L β = 0
    IsRootSet T ∧ IsLeviSpace T a ∧ centralSpace T = L := by
  intro T
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hL
  rw [show T = leviRoots R Q from (CorrectionMatrix.face_roots hR hQ).symm]
  refine ⟨isRootSet_leviRoots hR hQ, isLeviSpace_leviRoots_of_mem_faces hR ha hQ, ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_faces_iff.mp hQ
  rw [faceSpace_posSet_eq hR ha hq]
  ext x
  rw [mem_centralSpace_iff, mem_leviSpaceOf_iff]
  simp only [mem_leviRoots_posSet hR, and_imp]

variable {A : Tests} (p : Filter A.Index) {T : Type*} [AddCommGroup T] [Module ℂ T]
  (r : T →ₗ[ℂ] A.Q) (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p r))
  {ι : Type*} (B : Module.Basis ι ℂ (geometricAt A p))
  (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
  (b : ι → Finset (I → ℤ) → ℝ)

/-- Contracting the inverse coefficient of a basis vector with `w`. -/
private lemma contract (hb : ∀ i, germ F I (classSum F S n J (b i)) ∈ U F S n J) (i : ι) :
    (TensorProduct.rid ℂ (U F S n J) (w.lTensor (U F S n J)
      (inverseRhoJ p r B F S n J b hb (B i)))).val =
    w ((orbitalAnn p r).mkQ (B i)) • germ F I (inverseClassSum F S n J (b i)) := by
  rw [inverseRhoJ, LinearMap.smul_apply, rhoJ, Module.Basis.constr_basis, map_smul,
    LinearMap.lTensor_tmul, map_smul, TensorProduct.rid_tmul, inverseClassSum, map_smul]
  exact smul_comm ((-1 : ℂ) ^ n) (w ((orbitalAnn p r).mkQ (B i)))
    (germ F I (classSum F S n J (b i)))

end OrbitalRows
open OrbitalRows

universe u v w z s y

set_option maxHeartbeats 1200000 in
/-- MW II.3.2(ii): the corrected row estimates on a basis give the signed orbital
tensor expansion on the whole geometric fibre. -/
theorem orbitalExpansion : OrbitalExpansionStatement.{u,v,w,z,s,y} := by
  intro A p ι B F _ _ _ _ _ I _ S d hd E _ _ _ R a hR ha q χ e X hχ
    T _ _ r w f c roots C n b h
  let hb := fun L J i => classGerm_mem F (C L) (n L) J (b L i)
  refine ⟨hb, fun γ => ?_⟩
  have hγ : γ ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨i,rfl⟩ := hγ
    let k := fun L => w L ((orbitalAnn p (r L)).mkQ (B i))
    let g := fun L J => k L • inverseClassSum F (C L) (n L) J (b L i)
    refine ⟨∑ L ∈ leviSpaces R a, ∑ J ∈ classes (C L) (n L), g L J, ?_, ?_⟩
    · have he := correctionExpansion F I S d hd R a hR ha (q i) χ
        (fun α hα => (hχ α hα).1) k (fun L => f L (B i)) (h i)
      refine (congrArg (Equivalent S d (f a (B i))) ?_).mp he
      funext t
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun L hL => ?_
      obtain ⟨h₁,h₂,h₃⟩ := cut hR ha hL
      have hs : (restrictedRoots a (roots L)).erase 0 ⊆ (restrictedRoots a R).erase 0 :=
        Finset.erase_subset_erase _ (Finset.image_mono (restrictedRoot a)
          (Finset.filter_subset (fun β => restrictedRoot L β = 0) R))
      have hx := coordinateExpansion F I (roots L) a h₁ h₂ (q i) χ e
        (fun α hα => (hχ α (hs hα)).2) t
      change centralSpace (roots L) = L at h₃
      rw [h₃] at hx
      rw [leviCorrection, hx, Finset.sum_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun J _ => ?_
      exact mul_comm _ _
    · rw [map_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun J _ => (contract p (r L) (w L) B F (C L) (n L) J
        (b L) (hb L J) i).symm
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero]; exact Equivalent.refl S hd _
    · simp
  | add x y _ _ hx hy =>
    obtain ⟨g,hg,eg⟩ := hx
    obtain ⟨j,hj,ej⟩ := hy
    refine ⟨g + j, by rw [map_add]; exact hg.add hd hj, ?_⟩
    rw [map_add, eg, ej]
    simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib]
  | smul z x _ hx =>
    obtain ⟨g,hg,eg⟩ := hx
    refine ⟨z • g, by rw [map_smul]; exact hg.smul z, ?_⟩
    rw [map_smul, eg]
    simp only [map_smul, Submodule.coe_smul_of_tower, Finset.smul_sum]

end Langlands.Stabilization.Local.Weighted.Expansions
