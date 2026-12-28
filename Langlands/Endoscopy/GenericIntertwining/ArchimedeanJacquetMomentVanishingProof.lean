import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentVanishingStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMomentDerivative
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalContinuationReduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWhittakerProof

/-! # A uniform weight bound for twisted derivatives of Jacquet moments -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module
open scoped _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

private theorem product_weight_bound {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A : End ℂ E) :
    ∃ m : ℤ, ∀ {r : ℕ} (Y : Fin r → End ℂ E) (w : Fin r → ℤ),
      (∀ i, ⁅A, Y i⁆ = (w i : ℝ) • Y i) →
      ∀ l : List (Fin r), m < (l.map w).sum → (l.reverse.map Y).prod = 0 := by
  let L := LieAlgebra.ad ℝ (End ℂ E) A
  obtain ⟨b, hb⟩ := (End.finite_hasEigenvalue L).bddAbove
  obtain ⟨m, hm⟩ := exists_int_gt b
  refine ⟨m, ?_⟩
  intro r Y w hY l hl
  have wt (s : List (Fin r)) : ⁅A, (s.reverse.map Y).prod⁆ =
      ((s.map w).sum : ℝ) • (s.reverse.map Y).prod := by
    induction s with
    | nil => simp [Ring.lie_def]
    | cons i s ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, Int.cast_add]
      rw [show ∀ B C : End ℂ E, ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ from
        fun B C => by simp only [Ring.lie_def]; noncomm_ring, ih, hY,
        smul_mul_assoc, mul_smul_comm, add_smul, add_comm]
  by_contra hne
  have hle : ((l.map w).sum : ℝ) ≤ b :=
    hb (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (wt l), hne⟩)
  exact hle.not_gt (hm.trans (by exact_mod_cast hl))

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {U : Subgroup G} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}

/-- Differentiating the Whittaker identity only needs continuity on smooth sections. -/
theorem whittaker_indDerivative (hu : σ.IsUnitary)
    (J : Whittaker.functionals U χ (Ind P σ x))
    (hJ : Continuous[P.smoothInductionTopology σ x, inferInstance] J.val)
    (X : R.lieAlgebra) (a : ℝ → U) (ψ : ℂ) (ha : ∀ t, (a t : G) = R.exp (t • X))
    (hd : HasDerivAt (fun t => (χ (a t) : ℂ)) ψ 0) (F : P.normalizedInductionSmooth σ x) :
    J.val (indDerivative σ x X F) = ψ * J.val F := by
  let L : StrongDual ℂ (P.smoothInductionFrechet σ x hu).Space := ⟨J.val, hJ⟩
  have h := (P.hasLieDerivative_smoothInduction σ x hu X F).hasDerivAt L 1
  simp only [one_mul, map_one] at h
  change HasDerivAt (fun t : ℝ => J.val (Ind P σ x (R.exp (t • X)) F))
    (J.val (indDerivative σ x X F)) 0 at h
  have e (t : ℝ) : J.val (Ind P σ x (R.exp (t • X)) F) = (χ (a t) : ℂ) * J.val F := by
    rw [← ha]
    exact J.property (a t) F
  simp_rw [e] at h
  exact h.unique (hd.mul_const (J.val F))

variable {j : ℕ}

local notation "E" => P.nilradicalCoeffSpace j
local notation "δ" => P.determinantShift j
local notation "d" => IsTranslationSpace.leftDerivative (P.isTranslationSpace_nilradicalCoeffSpace j) R

private theorem transfer_word (J : Dual ℂ (P.normalizedInductionSmooth σ x))
    {r : ℕ} (X : Fin r → R.lieAlgebra) (ψ : Fin r → ℂ)
    (hJ : ∀ i F, J (indDerivative σ x (X i) F) = ψ i * J F)
    (F : P.normalizedInductionSmooth σ (x + δ)) (e : E) (l : List (Fin r)) :
    J (momentMul σ x e (l.foldr (fun i H =>
      indDerivative σ (x + δ) (X i) H - ψ i • H) F)) =
      J (momentMul σ x ((l.reverse.map (fun i => -d (X i))).prod e) F) := by
  induction l generalizing e with
  | nil => simp
  | cons i l ih =>
    let H := l.foldr (fun i H => indDerivative σ (x + δ) (X i) H - ψ i • H) F
    have h := hJ i (momentMul σ x e H)
    rw [indDerivative_momentMul, map_add] at h
    rw [List.foldr_cons, map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
    rw [List.reverse_cons, List.map_append, List.prod_append, End.mul_apply,
      List.map_singleton, List.prod_singleton, ← ih]
    change J (momentMul σ x e (indDerivative σ (x + δ) (X i) H)) -
      ψ i * J (momentMul σ x e H) = J (momentMul σ x (-(d (X i) e)) H)
    have he : momentMul σ x (-(d (X i) e)) H = -(momentMul σ x (d (X i) e) H) := by
      apply Subtype.ext
      funext g
      simp only [momentMul_apply, Submodule.coe_neg, Pi.neg_apply, neg_smul]
    rw [he, map_neg, ← h, sub_add_cancel_right]

set_option maxHeartbeats 800000 in
/-- The weight threshold comes from the action on the finite coefficient space. -/
theorem jacquetMomentVanishing : JacquetMomentVanishing.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R P j D
  let dR := (P.isTranslationSpace_nilradicalCoeffSpace j).leftDerivative R
  obtain ⟨m, hm⟩ := product_weight_bound (dR D)
  refine ⟨m, ?_⟩
  intro B U c χ σ ω x hc hu hw hi e F
  let J := integralFunctional jacquetIntegralWhittaker hc hw x hi
  have hJ := continuous_of_integral hu hw J (fun F => ⟨hi F, rfl⟩)
  have eq (H : P.normalizedInductionSmooth σ (x + P.determinantShift j)) :
      (fun n : c.domain => e.val (n.val⁻¹ * c.long) * integrand c χ ω H n) =
        integrand c χ ω (momentMul σ x e H) := by
    funext n
    simp only [integrand, momentMul_apply, map_smul, smul_eq_mul, mul_assoc]
  refine ⟨by rw [eq]; exact hi _, ?_⟩
  intro r X w a ψ hX ha hψ l hl H
  have ht := transfer_word J.val X ψ
    (fun i => whittaker_indDerivative hu J hJ (X i) (a i) (ψ i) (ha i) (hψ i)) F e l
  have hp := hm (fun i => -dR (X i)) w (by
    intro i
    have h := (P.isTranslationSpace_nilradicalCoeffSpace j).leftDerivative_lie R D (-(X i))
    rw [lie_neg, hX, ← smul_neg, map_smul, map_neg] at h
    exact h.symm) l hl
  change (∫ n, (fun n : c.domain => e.val (n.val⁻¹ * c.long) * integrand c χ ω H n) n ∂c.μ) = 0
  simp_rw [congrFun (eq H) _]
  change J.val (momentMul σ x e H) = 0
  change J.val (momentMul σ x e H) =
    J.val (momentMul σ x ((l.reverse.map (fun i => -dR (X i))).prod e) F) at ht
  rw [ht, hp, LinearMap.zero_apply]
  have hz : momentMul σ x (0 : P.nilradicalCoeffSpace j) F = 0 := by
    apply Subtype.ext
    funext g
    simp only [momentMul_apply, Submodule.coe_zero, Pi.zero_apply, zero_smul]
  rw [hz, map_zero]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
