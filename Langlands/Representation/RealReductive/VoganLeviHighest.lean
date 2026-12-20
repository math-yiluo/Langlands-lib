import Langlands.Representation.RealReductive.VoganCompactSplitting
import Langlands.Representation.RealReductive.VoganNilSplitTrace

/-! # A compact Levi intertwiner with image killed by the compact nilradical -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup VoganLieResolution LieAlgebra RealGrading
open scoped TensorProduct
open private RealReductiveGroup.pos_mem from Langlands.Representation.RealReductive.VoganSimpleCrossing
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "C" => R.compactModel

variable (R) in
/-- Identification of the ambient compact Lie algebra with its realization in the model pair. -/
def RealReductiveGroup.modelPairLie : R.kAlgebra →ₗ⁅ℂ⁆ (C).kAlgebra :=
  R.intoModelK.comp R.compactModelComplex.symm.toLieHom

theorem RealReductiveGroup.CompactModelFlag.real_grades {T : LieSubalgebra ℝ (C).lieAlgebra}
    (F : R.CompactModelFlag T) (ht : (C).IsCompactCartan T) (Y : T) :
    IsRealAdBasis (F.point Y).val F.flag.basis.b (fun i => (F.weight i Y).im) := by
  intro i
  have hr : (F.weight i Y).re = 0 := by
    by_cases h : F.weight i = 0
    · simp [h]
    exact (compactCartanRootNegation (C) T ht _ (F.compact i h).1).1 Y
  have he : F.flag.basis.w i (F.point Y) = ((F.weight i Y).im : ℂ) := by
    rw [point,map_smul,smul_eq_mul]
    change -Complex.I * F.weight i Y = _
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re,hr]
  rw [← he]
  exact (LieModule.mem_weightSpace _ _).mp (F.flag.basis.mem i) (F.point Y)

namespace VoganCharacterData.BottomCartan.MatchingHighest
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {B : γ.BottomCartan}
  {h : Q.HasRootGeometry γ.cartan γ.weight} {μ : VoganCompactType.{u,v,w} Q.levi.group}
  (H : B.MatchingHighest h μ)
local notation "L" => Q.levi.group
local notation "j" => Q.compactLieInclusion
local notation "a" => Q.transferLie μ
local notation "r" => H.test.lieAction.comp Q.modelK
local notation "Z" => γ.compactGradingPoint

theorem model_eigen (Y : B.T) : (r) (B.liftOne h Y) H.y = H.weight Y • H.y := by
  have he := ((C).mem_compactCartanKWeightSpace B.ht).mp
    (((C).mem_compactCartanKWeightSpace_iff_complex B.ht).mpr
      (((C).mem_compactCartanKHighestWeightSpace B.ht).mp H.mem).1) Y
  have he' : Q.modelK (B.liftOne h Y) =
      ((C).complexCartanInKEquiv B.ht ((C).complexCartanOne Y)).val :=
    Subtype.ext (B.model_liftOne h Y)
  rw [LieHom.comp_apply,he']
  exact he

theorem common_scalar (E : (L).kAlgebra) {α : B.T →ₗ[ℝ] ℂ}
    (he : Q.modelInclusion E ∈ (C).rootSpace B.T α) (ha : α ≠ 0 → (C).IsCompactRoot B.T α)
    (hu : 0 ≤ (α B.U).im) : ∃ c : ℂ, (a) E H.x = c • H.x ∧ (r) E H.y = c • H.y := by
  by_cases hz : α = 0
  · subst α
    obtain ⟨X,Y,heq⟩ := (C).exists_cartan_parts_of_mem_zeroRootSpace B.ht.1 he
    have he' : E = B.liftOne h X + Complex.I • B.liftOne h Y := by
      apply Q.modelInclusion_injective
      rw [map_add,map_smul,B.model_liftOne,B.model_liftOne,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      exact heq
    refine ⟨H.weight X + Complex.I * H.weight Y,?_⟩
    rw [he']
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,H.highest.2.1,
      H.model_eigen,add_smul,smul_smul]
    exact ⟨trivial,trivial⟩
  · have hp : α ∈ B.positives := by
      refine ⟨(ha hz).1,hu.lt_of_ne fun heq => B.regular α (ha hz).1 ?_⟩
      exact Complex.ext ((compactCartanRootNegation (C) B.T B.ht α (ha hz).1).1 B.U) heq.symm
    refine ⟨0,?_⟩
    rw [zero_smul,zero_smul]
    exact ⟨H.highest.2.2 α hp E he,(((C).mem_compactCartanKHighestWeightSpace B.ht).mp
      H.mem).2 α ⟨hp,ha hz⟩ (Q.modelK E) he⟩

set_option maxHeartbeats 800000 in
theorem exists_map : ∃ f : μ.module.Space →ₗ[ℂ] H.test.Space, f H.x = H.y ∧
    (∀ X v, f ((a) X v) = (r) X (f v)) ∧ ∀ v, f v ∈ actionHull (r) (ℂ ∙ H.y) Set.univ := by
  obtain ⟨F⟩ := R.exists_compactModelFlag B.ht
  let b := F.flag.basis.b
  let D := (-Complex.I) • B.liftOne h B.U
  have hD : (j) D = (F.point B.U).val := by
    rw [F.point_val,← R.compactModelComplex_tmul]
    apply R.compactModelComplex.symm.injective
    change Q.modelInclusion D = R.compactModelComplex.symm _
    unfold D
    rw [map_smul,B.model_liftOne,TensorProduct.smul_tmul',smul_eq_mul,mul_one,LieEquiv.symm_apply_apply]
  have hd := F.real_grades B.ht B.D
  rw [F.point_val,B.hz] at hd
  obtain ⟨c,hc⟩ := hd.part_basis (· = 0) (j).toLinearMap Q.compactLieInclusion_injective (by
    rw [h.compactLevi_eq_ker]
    apply le_antisymm
    · apply le_iSup_of_le (⟨0,rfl⟩ : {s : ℝ // s = 0})
      simp
    · apply iSup_le
      rintro ⟨s,rfl⟩
      simp)
  have hu : IsRealAdBasis D c (fun i => (F.weight i.val B.U).im) := by
    intro i
    apply Q.compactLieInclusion_injective
    have hi : (j) (c i) = b i.val := hc i
    rw [LieHom.map_lie,hD,map_smul,hi]
    exact F.real_grades B.ht B.U i.val
  let τ : VoganCompactType.{u,v,u} (C) := ⟨H.test,H.finite,H.irred.1,fun W _ => H.irred.2 W⟩
  apply hu.matching_intertwiner (Q.splitsInvariant_transfer μ) (Q.splitsInvariant_model τ)
    H.highest.1 (z := -Complex.I * H.weight B.U)
  · unfold D
    rw [map_smul,LinearMap.smul_apply,H.highest.2.1,smul_smul]
  · change (r) D H.y = _
    unfold D
    rw [map_smul,LinearMap.smul_apply,H.model_eigen,smul_smul]
  · intro i hi
    apply H.common_scalar (c i) _ (F.compact i.val) hi
    have he : (j) (c i) = b i.val := hc i
    change R.compactModelComplex.symm ((j) (c i)) ∈ _
    rw [he]
    exact F.root_mem i.val

local notation "p" => H.test.lieAction.comp R.modelPairLie

theorem nil_highest (E : R.kAlgebra) (he : E ∈ Q.compactNilSpace) : (p) E H.y = 0 := by
  obtain ⟨F⟩ := R.exists_compactModelFlag B.ht
  have hd := F.real_grades B.ht B.D
  rw [F.point_val,B.hz] at hd
  obtain ⟨c,hc⟩ := hd.part_basis (0 < ·) Q.compactNilSpace.subtype Subtype.val_injective (by
    rw [Submodule.range_subtype,h.compactNil_eq_positive]; rfl)
  let d := (LinearMap.applyₗ (R := ℂ) H.y) ∘ₗ (p).toLinearMap ∘ₗ Q.compactNilSpace.subtype
  have hz : d = 0 := by
    apply c.ext
    intro i
    have hi : 0 < (F.weight i.val B.D).im := i.property
    have hn : F.weight i.val ≠ 0 := fun e => by simp [e] at hi
    have hp := RealReductiveGroup.pos_mem (C) B.ht B.hd B.chamber (F.compact i.val hn) hi
    change H.test.lieAction (R.modelPairLie (Q.compactNilSpace.subtype (c i))) H.y = 0
    rw [hc]
    exact (((C).mem_compactCartanKHighestWeightSpace B.ht).mp H.mem).2 _ hp _ (F.root_mem i.val)
  exact DFunLike.congr_fun hz ⟨E,he⟩

set_option maxHeartbeats 1000000 in
theorem nil_hull {v : H.test.Space} (hv : v ∈ actionHull (r) (ℂ ∙ H.y) Set.univ)
    (E : R.kAlgebra) (he : E ∈ Q.compactNilSpace) : (p) E v = 0 := by
  let N := ⨅ Y : Q.compactNilSpace, LinearMap.ker ((p) Y.val)
  have hn (x) : x ∈ N ↔ ∀ Y ∈ Q.compactNilSpace, (p) Y x = 0 := by
    simp only [N,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]
  have hle : ℂ ∙ H.y ≤ N := (Submodule.span_singleton_le_iff_mem _ _).mpr
    ((hn _).mpr H.nil_highest)
  refine (hn v).mp (hv N hle ?_) E he
  intro X _ x hx
  rw [hn] at hx ⊢
  intro Y hy
  have hb : ⁅(j) X,Y⁆ ∈ Q.compactNilSpace := Q.lie_mem_ambientNilradical X.val Y.val hy
  have hh := hx _ hb
  rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    hx Y hy,map_zero,zero_sub,neg_eq_zero] at hh
  exact hh

/-- The twisted Levi module has a nonzero Lie intertwiner into the model representation,
with image annihilated by the compact nilradical. -/
theorem exists_nil_map : ∃ f : μ.module.Space →ₗ[ℂ] H.test.Space, f ≠ 0 ∧
    (∀ X v, f ((a) X v) = (p) ((j) X) (f v)) ∧
    ∀ E ∈ Q.compactNilSpace, ∀ v, (p) E (f v) = 0 := by
  obtain ⟨f,hf,hi,hm⟩ := H.exists_map
  refine ⟨f,fun hz => H.ne ?_,hi,fun E he v => H.nil_hull (hm v) E he⟩
  rw [← hf,hz,LinearMap.zero_apply]

end VoganCharacterData.BottomCartan.MatchingHighest
end Langlands.RealReductive
