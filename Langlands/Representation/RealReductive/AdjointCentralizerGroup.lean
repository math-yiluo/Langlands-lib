import Langlands.Representation.RealReductive.AdjointEndExp
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The automorphisms of a complex Lie algebra fixing given vectors and commuting with given maps

Let `L` be a finite-dimensional complex Lie algebra, `Z` a set of vectors of `L` and `C` a set of
endomorphisms of `L`. `centralizerGroup Z C` is the subgroup of `(Module.End ℂ L)ˣ` made of the
Lie algebra automorphisms (in the form `u * ad a = ad (u a) * u`) that fix every `z ∈ Z` and
commute with every `c ∈ C`. For the normed structure of `AdjointEnd.normedRing`:

* it is closed (`isClosed_centralizerGroup`), so the closed-subgroup theorem of
  `Langlands.LinearLieGroup` applies;
* an element `D` of its Lie algebra `lieSubmodule` is a derivation of `L` that vanishes on `Z`
  and commutes with `C` (`derivation_of_mem_lieSubmodule`);
* `exp (ad Y)` lies in it when `ad Y` kills `Z` and commutes with `C`
  (`expUnit_ad_mem_centralizerGroup`), and so do finite products of such exponentials.
-/

noncomputable section

set_option autoImplicit false

open Module Langlands.LinearLieGroup Langlands.RealReductive.AdjointEnd

namespace Langlands.RealReductive.AdjointCentralizer

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [Module ℝ L]
  [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- The predicate defining `centralizerGroup Z C`, for an endomorphism `T`. -/
def IsCentralizing (Z : Set L) (C : Set (Module.End ℂ L)) (T : Module.End ℂ L) : Prop :=
  (∀ a : L, T * LieAlgebra.ad ℂ L a = LieAlgebra.ad ℂ L (T a) * T) ∧ (∀ z ∈ Z, T z = z) ∧
    ∀ c ∈ C, T * c = c * T

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem IsCentralizing.lie {Z : Set L} {C : Set (Module.End ℂ L)} {T : Module.End ℂ L}
    (hT : IsCentralizing Z C T) (a x : L) : T ⁅a, x⁆ = ⁅T a, T x⁆ := by
  have := LinearMap.congr_fun (hT.1 a) x
  simpa only [Module.End.mul_apply, LieAlgebra.ad_apply] using this

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem isCentralizing_of_lie {Z : Set L} {C : Set (Module.End ℂ L)} {T : Module.End ℂ L}
    (hlie : ∀ a x, T ⁅a, x⁆ = ⁅T a, T x⁆) (hZ : ∀ z ∈ Z, T z = z)
    (hC : ∀ c ∈ C, T * c = c * T) : IsCentralizing Z C T :=
  ⟨fun a => LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, LieAlgebra.ad_apply, hlie], hZ, hC⟩

variable (L) in
/-- **The group of automorphisms of `L` fixing `Z` and commuting with `C`.** -/
def centralizerGroup (Z : Set L) (C : Set (Module.End ℂ L)) : Subgroup (Module.End ℂ L)ˣ where
  carrier := {u | IsCentralizing Z C (u : Module.End ℂ L)}
  mul_mem' {u v} hu hv := by
    refine ⟨fun a => ?_, fun z hz => ?_, fun c hc => ?_⟩
    · rw [Units.val_mul, mul_assoc, hv.1 a, ← mul_assoc, hu.1 ((v : Module.End ℂ L) a), mul_assoc]
      rfl
    · rw [Units.val_mul, Module.End.mul_apply, hv.2.1 z hz, hu.2.1 z hz]
    · rw [Units.val_mul, mul_assoc, hv.2.2 c hc, ← mul_assoc, hu.2.2 c hc, mul_assoc]
  one_mem' := ⟨fun a => by simp, fun z _ => rfl, fun c _ => by simp⟩
  inv_mem' {u} hu := by
    refine ⟨fun a => ?_, fun z hz => ?_, fun c hc => ?_⟩
    · have h := hu.1 ((↑u⁻¹ : Module.End ℂ L) a)
      rw [← Module.End.mul_apply (u : Module.End ℂ L), Units.mul_inv, Module.End.one_apply] at h
      calc (↑u⁻¹ : Module.End ℂ L) * LieAlgebra.ad ℂ L a
          = (↑u⁻¹ : Module.End ℂ L) * LieAlgebra.ad ℂ L a * ((u : Module.End ℂ L) *
              (↑u⁻¹ : Module.End ℂ L)) := by rw [Units.mul_inv, mul_one]
        _ = (↑u⁻¹ : Module.End ℂ L) * ((u : Module.End ℂ L) *
              LieAlgebra.ad ℂ L ((↑u⁻¹ : Module.End ℂ L) a)) * (↑u⁻¹ : Module.End ℂ L) := by
            rw [h]; noncomm_ring
        _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · conv_lhs => rw [← hu.2.1 z hz]
      rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
    · calc (↑u⁻¹ : Module.End ℂ L) * c
          = (↑u⁻¹ : Module.End ℂ L) * c * ((u : Module.End ℂ L) * (↑u⁻¹ : Module.End ℂ L)) := by
            rw [Units.mul_inv, mul_one]
        _ = (↑u⁻¹ : Module.End ℂ L) * (c * (u : Module.End ℂ L)) * (↑u⁻¹ : Module.End ℂ L) := by
            noncomm_ring
        _ = (↑u⁻¹ : Module.End ℂ L) * ((u : Module.End ℂ L) * c) * (↑u⁻¹ : Module.End ℂ L) := by
            rw [← hu.2.2 c hc]
        _ = c * ↑u⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]

omit [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L] in
theorem mem_centralizerGroup {Z : Set L} {C : Set (Module.End ℂ L)} {u : (Module.End ℂ L)ˣ} :
    u ∈ centralizerGroup L Z C ↔ IsCentralizing Z C (u : Module.End ℂ L) :=
  Iff.rfl

/-- `centralizerGroup L Z C` is closed in the units of `Module.End ℂ L`. -/
theorem isClosed_centralizerGroup (Z : Set L) (C : Set (Module.End ℂ L)) :
    IsClosed (centralizerGroup L Z C : Set (Module.End ℂ L)ˣ) := by
  have hS : IsClosed {T : Module.End ℂ L | IsCentralizing Z C T} := by
    have hset : {T : Module.End ℂ L | IsCentralizing Z C T} =
        (⋂ a : L, {T | T * LieAlgebra.ad ℂ L a = LieAlgebra.ad ℂ L (T a) * T}) ∩
          ((⋂ z ∈ Z, {T : Module.End ℂ L | T z = z}) ∩ ⋂ c ∈ C, {T | T * c = c * T}) := by
      ext T
      simp only [IsCentralizing, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    refine IsClosed.inter (isClosed_iInter fun a => ?_) (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_id.mul continuous_const)
        (((adEval L a).continuous).mul continuous_id)
    · refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
      have : {T : Module.End ℂ L | T z = z} =
          ⋂ f : Module.Dual ℂ L, {T : Module.End ℂ L | f (T z) = f z} := by
        ext T
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h f; rw [h]
        · intro h
          rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
          intro f
          rw [map_sub, h f, sub_self]
      rw [this]
      refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
      exact LinearMap.continuous_of_finiteDimensional
        (f ∘ₗ (LinearMap.applyₗ (R := ℂ) (M := L) (M₂ := L) z))
    · refine isClosed_iInter fun c => isClosed_iInter fun _ => ?_
      exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  exact hS.preimage Units.continuous_val

/-- An element of the Lie algebra of `centralizerGroup L Z C` is a derivation of `L` vanishing
on `Z` and commuting with `C`. -/
theorem derivation_of_mem_lieSubmodule {Z : Set L} {C : Set (Module.End ℂ L)} {D : Module.End ℂ L}
    (hD : D ∈ lieSubmodule (centralizerGroup L Z C) (isClosed_centralizerGroup Z C)) :
    (∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) ∧ (∀ z ∈ Z, D z = 0) ∧
      ∀ c ∈ C, D * c = c * D := by
  rw [mem_lieSubmodule] at hD
  refine ⟨fun x y => ?_, fun z hz => ?_, fun c hc => ?_⟩
  · have h := mul_ad_of_forall_exp (D := D) (a := x) fun t => (hD t).1 x
    have := LinearMap.congr_fun h y
    simpa only [Module.End.mul_apply, LinearMap.add_apply, LieAlgebra.ad_apply] using this
  · by_contra hne
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ L, f (D z) ≠ 0 := by
      by_contra! hall
      exact hne ((Module.forall_dual_apply_eq_zero_iff ℂ (D z)).mp hall)
    have hR := mul_eq_zero_of_forall_exp (D := D) (R := f.smulRight z) fun t => by
      apply LinearMap.ext
      intro v
      rw [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul]
      have := (hD t).2.1 z hz
      rw [coe_expUnit] at this
      rw [this]
    have := LinearMap.congr_fun hR (D z)
    rw [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, LinearMap.zero_apply] at this
    exact hf (by
      rcases smul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hne)
  · exact mul_comm_of_forall_exp fun t => (hD t).2.2 c hc

/-- For `ad Y` killing `Z` and commuting with `C`, `exp (ad Y)` lies in `centralizerGroup L Z C`. -/
theorem expUnit_ad_mem_centralizerGroup {Z : Set L} {C : Set (Module.End ℂ L)} {Y : L}
    (hZ : ∀ z ∈ Z, ⁅Y, z⁆ = 0) (hC : ∀ c ∈ C, LieAlgebra.ad ℂ L Y * c = c * LieAlgebra.ad ℂ L Y) :
    expUnit (Module.End ℂ L) (LieAlgebra.ad ℂ L Y) ∈ centralizerGroup L Z C := by
  refine ⟨fun a => ?_, fun z hz => ?_, fun c hc => ?_⟩
  · exact exp_mul_ad (fun x y => by simp only [LieAlgebra.ad_apply]; exact leibniz_lie Y x y) a
  · rw [coe_expUnit]
    by_cases hz0 : z = 0
    · rw [hz0, map_zero]
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ L, f z ≠ 0 := by
      by_contra! hall
      exact hz0 ((Module.forall_dual_apply_eq_zero_iff ℂ z).mp hall)
    have hR := exp_mul_eq_of_mul_eq_zero (D := LieAlgebra.ad ℂ L Y) (R := f.smulRight z) (by
      apply LinearMap.ext
      intro v
      rw [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, LieAlgebra.ad_apply,
        hZ z hz, smul_zero, LinearMap.zero_apply])
    have := LinearMap.congr_fun hR z
    rw [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul] at this
    exact smul_right_injective L hf this
  · rw [coe_expUnit]
    exact ((Commute.exp_left (hC c hc))).eq

end Langlands.RealReductive.AdjointCentralizer
