import Langlands.Representation.RealReductive.VoganBottomCoefficient
import Langlands.Representation.RealReductive.VoganMixedCharacter

/-! # Extremal grading on alternating cochains -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t
variable {n : ℕ} {I : Type} [Fintype I]

/-- A selection without repetitions or zeros reaching the positive sum
must select exactly the positive entries. -/
theorem VoganLieResolution.selection_of_trace_le (d : I → ℝ) (j : Fin n → I)
    (hj : Function.Injective j) (hn : ∀ i, d (j i) ≠ 0)
    (hl : positiveGradeTrace d d ≤ ∑ i, d (j i)) :
    n = Fintype.card {i // 0 < d i} ∧ (∀ i, 0 < d (j i)) ∧
      (∑ i, d (j i)) = positiveGradeTrace d d := by
  classical
  let S := Finset.univ.image j
  have he : (∑ i, d (j i)) = ∑ i : I, if i ∈ S then d i else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact (Finset.sum_image hj.injOn).symm
  rw [he] at hl
  have hp (i : I) (_ : i ∈ Finset.univ) : (if i ∈ S then d i else 0) ≤
      if 0 < d i then d i else 0 := by split_ifs <;> order
  have hsum := le_antisymm (Finset.sum_le_sum hp) hl
  have hi := (Finset.sum_eq_sum_iff_of_le hp).mp hsum
  have hm (i : I) : i ∈ S ↔ 0 < d i := by
    have h := hi i (Finset.mem_univ i)
    constructor
    · intro hx
      by_contra hh
      rw [ite_eq_left hx,ite_eq_right hh] at h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact hn k h
    · intro hx
      by_contra hh
      rw [ite_eq_right hh,ite_eq_left hx] at h
      exact hx.ne h
  refine ⟨?_,(fun i => (hm _).mp (Finset.mem_image_of_mem j (Finset.mem_univ i))),he.trans hsum⟩
  have hs : Finset.univ.filter (fun i => 0 < d i) = S := by ext i; simp [hm]
  rw [Fintype.card_subtype,hs,Finset.card_image_of_injective _ hj,Finset.card_univ,Fintype.card_fin]

namespace VoganThetaParabolic
open Coinduced
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {V : ModuleRep.{v,u,t} Q.parabolicPair}
  {μ : VoganCompactType.{u,v,0} Q.levi.group} {τ : VoganCompactType.{u,v,0} R}
local notation "Z" => γ.compactGradingPoint
local notation "π" => lieAction Q V
local notation "σ" => τ.module.lieAction

/-- The compact nilradical viewed in the compact algebra or in the ambient algebra. -/
def compactNilEquiv (Q : VoganThetaParabolic R) : Q.compactNilSpace ≃ₗ[ℂ] Q.compactNilradical where
  toFun x := ⟨x.val.val,x.property,x.val.property⟩
  invFun x := ⟨⟨x.val,x.property.2⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem degree_eq_compactNilSpace (Q : VoganThetaParabolic R) :
    Q.degree = Module.finrank ℂ Q.compactNilSpace :=
  Q.degree_eq_finrank.trans Q.compactNilEquiv.finrank_eq.symm

theorem HasRootGeometry.degree_eq_card (h : Q.HasRootGeometry γ.cartan γ.weight)
    {b : Module.Basis I ℂ R.kAlgebra} {d : I → ℝ} (hd : IsRealAdBasis (Z) b d) :
    Q.degree = Fintype.card {i // 0 < d i} := by
  obtain ⟨c,_⟩ := hd.part_basis (0 < ·) Q.compactNilSpace.subtype Subtype.val_injective
    (by rw [Submodule.range_subtype,h.compactNil_eq_positive]; rfl)
  exact Q.degree_eq_compactNilSpace.trans (Module.finrank_eq_card_basis c)

/-- Horizontality and the infinitesimal cochain identity at the grading point. -/
structure IsGradedCochain (γ : VoganCharacterData R) (τ : VoganCompactType.{u,v,0} R)
    (V : ModuleRep.{v,u,t} Q.parabolicPair)
    (F : R.kAlgebra [⋀^Fin n]→ₗ[ℂ] (τ.module.Space →ₗ[ℂ] space Q V)) : Prop where
  horizontal : ∀ (x : Fin n → R.kAlgebra) i, x i ∈ LinearMap.range Q.compactLieInclusion.toLinearMap → F x = 0
  graded : ∀ x v, lieAction Q V γ.compactGradingPoint.val (F x v) =
    F x (τ.module.lieAction γ.compactGradingPoint v) +
    ∑ i, F (Function.update x i ⁅γ.compactGradingPoint,x i⁆) v

namespace IsGradedCochain
variable {F : R.kAlgebra [⋀^Fin n]→ₗ[ℂ] (τ.module.Space →ₗ[ℂ] space Q V)}
  (hf : IsGradedCochain γ τ V F) (h : Q.HasRootGeometry γ.cartan γ.weight)
  (D : BottomTest γ Q μ τ h.bottomValue)
  (hz : HasCoefficientScalar γ V (h.bottomValue + h.compactTrace))
include hf

theorem shift {x : Fin n → R.kAlgebra} {d : Fin n → ℝ}
    (he : ∀ i, ⁅Z,x i⁆ = (d i : ℂ) • x i) :
    IsGradingShift γ τ V ((∑ i, d i : ℝ) : ℂ) (F x) := by
  intro v
  rw [hf.graded]
  simp only [he,AlternatingMap.map_update_smul,Function.update_eq_self,
    LinearMap.smul_apply,← Finset.sum_smul,Complex.ofReal_sum]

include hz D in
theorem exists_positive_tuple (hn : F ≠ 0) : n = Q.degree ∧
    ∃ (x : Fin n → Q.compactNilSpace) (v : μ.module.Space),
      evaluation Q V (F (fun i => (x i).val) (D.f v)) ≠ 0 := by
  classical
  obtain ⟨m,_,b,_,d,_,_,_,hd,_,_,_⟩ := joint_compact_bases γ.gradingGenerator
    γ.gradingGenerator (lie_self _)
  change IsRealAdBasis (Z) b d at hd
  have hx : ∃ j : Fin n → Fin m, Function.Injective j ∧ F (fun i => b (j i)) ≠ 0 := by
    by_contra! hh
    exact hn (b.ext_alternating fun j hj => hh j hj)
  obtain ⟨j,hj,hne⟩ := hx
  let x := fun i => b (j i)
  have h0 (i) : d (j i) ≠ 0 := by
    intro he
    apply hne
    apply hf.horizontal x i
    rw [h.compactLevi_eq_ker,LinearMap.mem_ker,LieAlgebra.ad_apply]
    change ⁅Z,b (j i)⁆ = 0
    rw [hd,he,Complex.ofReal_zero,zero_smul]
  have hs := hf.shift (x := x) (d := d ∘ j) fun i => hd (j i)
  have ht : h.compactTrace.re ≤ ∑ i, d (j i) := by
    by_contra! hl
    exact hne (LinearMap.ext (hs.zero_of_lt h D hz (by rw [Complex.ofReal_re]; exact hl)))
  obtain ⟨hc,hp,hsum⟩ := selection_of_trace_le d j hj h0 ((h.compactTrace_re hd).symm.trans_le ht)
  refine ⟨hc.trans (h.degree_eq_card hd).symm,?_⟩
  have hm (i) : x i ∈ Q.compactNilSpace := by
    rw [h.compactNil_eq_positive]
    exact Submodule.mem_iSup_of_mem (⟨d (j i),hp i⟩ : {r : ℝ // 0 < r})
      (Module.End.mem_eigenspace_iff.mpr (hd (j i)))
  have he := (hsum.trans (h.compactTrace_re hd).symm).le
  refine ⟨fun i => ⟨x i,hm i⟩,?_⟩
  by_contra! hh
  apply hne
  refine LinearMap.ext fun v => ?_
  change F x v = 0
  rw [hs.apply_eq h D hz (by rw [Complex.ofReal_re]; exact he),hh,map_zero]

end IsGradedCochain
end VoganThetaParabolic
end Langlands.RealReductive
