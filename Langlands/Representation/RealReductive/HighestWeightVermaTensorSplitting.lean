import Langlands.Representation.RealReductive.HighestWeightVermaLift
import Langlands.Representation.RealReductive.HighestWeightTensorSeparation
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction

/-! # Splitting off an extremal Verma module from a tensor product -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Algebra.HarishChandra
open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive

open private apply_positive_mem_span_of_weight_lt from
  Langlands.Representation.RealReductive.HighestWeightTensorFiltration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V W F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup F] [Module ℂ F] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- A split quotient of Lie modules whose associated projection is given by
a central element with prescribed character value one. -/
def HasCentralLieSplitting (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (d' : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (χ : Z →ₐ[ℂ] ℂ) : Prop :=
  ∃ (p : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V) (e : Z), χ e = 1 ∧
    (∀ Y v, p (d Y v) = d' Y (p v)) ∧ (∀ Y w, s (d' Y w) = d Y (s w)) ∧
    (∀ w, p (s w) = w) ∧ ∀ v, s (p v) = lift ℂ d (e : U) v

private theorem eq_of_tensor_generators [Fintype I] (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (m : V) (hc : cyclicLieSubmodule dV m = ⊤)
    (b : Module.Basis I ℂ F) (P Q : Module.End ℂ (V ⊗[ℂ] F))
    (hP : ∀ Y v, P (tensorLieAction dV dF Y v) = tensorLieAction dV dF Y (P v))
    (hQ : ∀ Y v, Q (tensorLieAction dV dF Y v) = tensorLieAction dV dF Y (Q v))
    (he : ∀ i, P (m ⊗ₜ[ℂ] b i) = Q (m ⊗ₜ[ℂ] b i)) : P = Q := by
  have h : highestWeightTensorSpan dV dF m b Finset.univ ≤ (P - Q).ker := by
    apply iSup₂_le
    intro i _
    apply cyclicLieSubmodule_le_of_stable
    · intro Y v hv
      change P v - Q v = 0 at hv
      change P (tensorLieAction dV dF Y v) - Q (tensorLieAction dV dF Y v) = 0
      rw [hP, hQ, sub_eq_zero.mp hv, sub_self]
    · exact sub_eq_zero.mpr (he i)
  rw [highestWeightTensorSpan_univ_of_cyclic dV dF m b hc] at h
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique h))

private theorem kills_positive_of_min_grade
    (B : SortedWeightBasis H X) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (i : I) (hi : ∀ j, (η i X).re ≤ (η j X).re)
    (T : F →ₗ[ℂ] W) (hT : ∀ j, j ≠ i → T (b j) = 0)
    {Y : L} (hY : Y ∈ positiveRootSubmodule H X) (f : F) : T (dF Y f) = 0 := by
  have he : T.comp (dF Y) = 0 := by
    apply b.ext
    intro j
    have hspan : Submodule.span ℂ (b '' {k | (η j X).re < (η k X).re}) ≤ T.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      exact hT k (fun h => (hi j).not_gt (h ▸ hk))
    exact hspan (apply_positive_mem_span_of_weight_lt B dF b η hb j hY)
  exact DFunLike.congr_fun he f

private theorem exists_tensor_projection
    (B : SortedWeightBasis H X) (ν : H →ₗ[ℂ] ℂ) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (i : I) (hi : ∀ j, (η i X).re ≤ (η j X).re)
    (d' : L →ₗ⁅ℂ⁆ Module.End ℂ W) (w : W)
    (hk : ∀ Y ∈ positiveRootSubmodule H X, d' Y w = 0)
    (hw : ∀ h : H, d' h w = (ν + η i) h • w) (hc : cyclicLieSubmodule d' w = ⊤) :
    let m := (vermaIdeal H X (-ν)).mkQ (1 : U)
    let d := tensorLieAction (highestWeightVermaLieAction H X ν) dF
    ∃ p : ((U ⧸ vermaIdeal H X (-ν)) ⊗[ℂ] F) →ₗ[ℂ] W,
      (∀ Y v, p (d Y v) = d' Y (p v)) ∧ Function.Surjective p ∧ p (m ⊗ₜ[ℂ] b i) = w ∧
      ∀ j, j ≠ i → p (m ⊗ₜ[ℂ] b j) = 0 := by
  classical
  let T := (b.coord i).smulRight w
  have hiT : T (b i) = w := by simp [T, Module.Basis.coord_apply]
  have hjT (j : I) (hj : j ≠ i) : T (b j) = 0 := by
    simp [T, Module.Basis.coord_apply, Ne.symm hj]
  have hTk (Y : L) (hY : Y ∈ positiveRootSubmodule H X) : BGChase.homLie dF d' Y T = 0 := by
    apply LinearMap.ext
    intro f
    change d' Y (T f) - T (dF Y f) = 0
    rw [kills_positive_of_min_grade B dF b η hb i hi T hjT hY]
    change d' Y (b.coord i f • w) - 0 = 0
    rw [map_smul, hk Y hY, smul_zero, sub_zero]
  have hTw (h : H) : BGChase.homLie dF d' h T = ν h • T := by
    apply b.ext
    intro j
    change d' h (T (b j)) - T (dF h (b j)) = ν h • T (b j)
    rw [hb, map_smul]
    by_cases hj : j = i
    · subst j
      rw [hiT, hw, LinearMap.add_apply, add_smul, add_sub_cancel_right]
    · rw [hjT j hj, map_zero, smul_zero, smul_zero, sub_zero]
  refine ⟨highestWeightVermaTensorLift dF d' T hTk hTw,
    highestWeightVermaTensorLift_lie _ _ _ _ _,
    highestWeightVermaTensorLift_surjective _ _ _ _ _ (b i) (by rwa [hiT]), ?_, ?_⟩
  · exact (highestWeightVermaTensorLift_unit _ _ _ _ _ _).trans hiT
  · intro j hj
    exact (highestWeightVermaTensorLift_unit _ _ _ _ _ _).trans (hjT j hj)

set_option maxHeartbeats 600000 in
/-- If a minimum-grade weight has shifted central character distinct from
all other basis indices, the shifted Verma module splits off the tensor
product by a central projector. -/
theorem hasCentralLieSplitting_verma_tensor [Fintype I]
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (ν : H →ₗ[ℂ] ℂ) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (i : I) (hi : ∀ j, (η i X).re ≤ (η j X).re)
    (hne : ∀ j, j ≠ i → B.highestWeightCharacter hab (ν + η i) ≠
      B.highestWeightCharacter hab (ν + η j)) :
    HasCentralLieSplitting (tensorLieAction (highestWeightVermaLieAction H X ν) dF)
      (highestWeightVermaLieAction H X (ν + η i)) (B.highestWeightCharacter hab (ν + η i)) := by
  classical
  let dV := highestWeightVermaLieAction H X ν
  let d := tensorLieAction dV dF
  let m := (vermaIdeal H X (-ν)).mkQ (1 : U)
  let d' := highestWeightVermaLieAction H X (ν + η i)
  let w := (vermaIdeal H X (-(ν + η i))).mkQ (1 : U)
  let χ := B.highestWeightCharacter hab (ν + η i)
  obtain ⟨hk, hw, hc⟩ := highestWeightVermaLieAction_unit H X ν
  obtain ⟨hk', hw', hc'⟩ := highestWeightVermaLieAction_unit H X (ν + η i)
  obtain ⟨p, hp, hsurj, hpi, hpj⟩ := exists_tensor_projection B ν dF b η hb i hi d' w hk' hw' hc'
  let r := Finset.univ.erase i
  have hr (j : I) (_ : j ∈ r) (k : I) (hjk : (η j X).re < (η k X).re) : k ∈ r :=
    Finset.mem_erase.mpr ⟨fun h => (hi j).not_gt (h ▸ hjk), Finset.mem_univ _⟩
  obtain ⟨e, he, hker⟩ := exists_center_killing_highestWeightTensorSpan B hab dV dF m ν hw hk
    b η hb χ r hr (fun j hj => hne j (Finset.mem_erase.mp hj).1)
  let E := lift ℂ d (e : U)
  let T := E.comp (TensorProduct.mk ℂ _ F m)
  have heq (f : F) : T f = E (m ⊗ₜ[ℂ] f) := rfl
  have he0 (j : I) (hj : j ≠ i) : T (b j) = 0 := by
    apply hker
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) (mem_cyclicLieSubmodule d _))
  have hcomm (Y : L) (v) : E (d Y v) = d Y (E v) := lift_center_commutes_lie d e Y v
  have hTk (Y : L) (hY : Y ∈ positiveRootSubmodule H X) : d Y (T (b i)) = 0 := by
    rw [heq, ← hcomm]
    change E (dV Y m ⊗ₜ[ℂ] b i + m ⊗ₜ[ℂ] dF Y (b i)) = 0
    rw [show dV Y m = 0 from hk Y hY, TensorProduct.zero_tmul, zero_add]
    exact kills_positive_of_min_grade B dF b η hb i hi T he0 hY (b i)
  have hTw (h : H) : d h (T (b i)) = (ν + η i) h • T (b i) := by
    rw [heq, ← hcomm]
    change E (dV h m ⊗ₜ[ℂ] b i + m ⊗ₜ[ℂ] dF h (b i)) = _
    rw [show dV h m = ν h • m from hw h, hb, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      LinearMap.add_apply, add_smul, map_add, map_smul, map_smul]
  let s := highestWeightVermaLift d (T (b i)) hTk hTw
  have hs (Y : L) (x) : s (d' Y x) = d Y (s x) := highestWeightVermaLift_lie _ _ _ _ Y x
  have hsw : s w = T (b i) := highestWeightVermaLift_unit _ _ _ _
  have hsp : s.comp p = E := by
    refine eq_of_tensor_generators dV dF m hc b _ _ ?_ hcomm ?_
    · intro Y v
      rw [LinearMap.comp_apply, hp, hs, LinearMap.comp_apply]
    · intro j
      rw [LinearMap.comp_apply]
      by_cases hj : j = i
      · subst j
        exact (congrArg s hpi).trans hsw
      · exact (congrArg s (hpj j hj)).trans ((map_zero s).trans (he0 j hj).symm)
  refine ⟨p, s, e, he, hp, hs, ?_, fun v => DFunLike.congr_fun hsp v⟩
  have hew : lift ℂ d' (e : U) w = w := by
    have h : lift ℂ d' (e : U) w = χ e • w :=
      B.lift_apply_eq_highestWeightCharacter_smul hab _ d' w hk' hw' e
    rw [h, he, one_smul]
  have heid : lift ℂ d' (e : U) = 1 := by
    have hle : cyclicLieSubmodule d' w ≤ (lift ℂ d' (e : U) - 1).ker := by
      apply cyclicLieSubmodule_le_of_stable
      · intro Y v hv
        change lift ℂ d' (e : U) v - v = 0 at hv
        change lift ℂ d' (e : U) (d' Y v) - d' Y v = 0
        rw [lift_center_commutes_lie, sub_eq_zero.mp hv, sub_self]
      · exact sub_eq_zero.mpr hew
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique (hc'.symm.le.trans hle)))
  intro x
  obtain ⟨v, rfl⟩ := hsurj x
  rw [show s (p v) = E v from DFunLike.congr_fun hsp v]
  have h : p (E v) = lift ℂ d' (e : U) (p v) := envelopingAction_intertwine d d' p hp e v
  rw [h, heid, Module.End.one_apply]

end Langlands.RealReductive
