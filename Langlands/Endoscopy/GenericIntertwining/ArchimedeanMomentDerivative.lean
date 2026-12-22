import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralEvaluation
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Infinitesimal translation of determinant moments -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands

open RealReductive Module MeasureTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductive.IsTranslationSpace

variable {E : Submodule ℂ (G → ℂ)} [FiniteDimensional ℂ E] (hE : IsTranslationSpace E)
  (R : RealReductiveGroup 𝔸 G)

/-- Infinitesimal left translation in the original function space. -/
def leftDerivative : R.lieAlgebra →ₗ[ℝ] End ℂ E :=
  let A : R.complexLieAlgebra →ₗ⁅ℂ⁆ End ℂ E :=
    (finCoord E).symm.lieConj.toLieHom.comp (hE.lieRep R)
  (A.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ ↥R.lieAlgebra 1)

theorem leftDerivative_lie (X Y : R.lieAlgebra) :
    hE.leftDerivative R ⁅X, Y⁆ = ⁅hE.leftDerivative R X, hE.leftDerivative R Y⁆ := by
  let A : R.complexLieAlgebra →ₗ⁅ℂ⁆ End ℂ E :=
    (finCoord E).symm.lieConj.toLieHom.comp (hE.lieRep R)
  change A ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Y⁆) = ⁅A ((1 : ℂ) ⊗ₜ[ℝ] X), A ((1 : ℂ) ⊗ₜ[ℝ] Y)⁆
  rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

theorem hasDerivAt_op (X : R.lieAlgebra) (e : E) (D : E →ₗ[ℂ] ℂ) (g : G) :
    HasDerivAt (fun t : ℝ => D (hE.op (g * R.exp (t • X)) e))
      (D (hE.op g (hE.leftDerivative R X e))) 0 := by
  let ℓ := (D.comp (finCoord E).symm.toLinearMap).toContinuousLinearMap
  have h := (hE.hasLieDerivativeFrechet_lieRep R X (finCoord E e)).hasDerivAt ℓ g
  change HasDerivAt (fun t : ℝ => D ((finCoord E).symm
    (hE.action (g * R.exp (t • X)) (finCoord E e))))
    (D ((finCoord E).symm (hE.action g (hE.lieRep R ((1 : ℂ) ⊗ₜ[ℝ] X) (finCoord E e))))) 0 at h
  simp only [action_apply, LinearEquiv.symm_apply_apply] at h
  exact h

theorem hasDerivAt_leftTranslate (X : R.lieAlgebra) (e : E) (y : G) :
    HasDerivAt (fun t : ℝ => e.val ((R.exp (t • X))⁻¹ * y))
      ((hE.leftDerivative R X e).val y) 0 := by
  let D := (LinearMap.proj y : (G → ℂ) →ₗ[ℂ] ℂ).comp E.subtype
  have h := hE.hasDerivAt_op R X e D 1
  simp only [one_mul, op_one] at h
  exact h

end RealReductive.IsTranslationSpace

namespace Endoscopy.GenericIntertwining.SmoothModel

variable {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual) {j : ℕ}

local notation "I" => P.normalizedInductionSmooth σ
local notation "δ" => P.determinantShift j
local notation "E" => P.nilradicalCoeffSpace j
local notation "d" => IsTranslationSpace.leftDerivative (P.isTranslationSpace_nilradicalCoeffSpace j) R

theorem indDerivative_momentMul (X : R.lieAlgebra) (e : E) (F : I (ν + δ)) :
    indDerivative σ ν X (momentMul σ ν e F) =
      momentMul σ ν (d X e) F + momentMul σ ν e (indDerivative σ (ν + δ) X F) := by
  apply ext_compact
  intro k
  have he := (P.isTranslationSpace_nilradicalCoeffSpace j).hasDerivAt_leftTranslate R X e k
  have h := he.smul (hasDerivAt_ind_compact σ (ν + δ) X F k)
  simp only [zero_smul, R.exp_zero, inv_one, one_mul] at h
  rw [add_comm (_ • _) (_ • _)] at h
  exact (hasDerivAt_ind_compact σ ν X (momentMul σ ν e F) k).unique h

theorem indDerivative_split_one (X : P.splitPart) (F : I ν) :
    (indDerivative σ ν (P.splitLieMap X) F).val 1 =
      (ν X + (P.rho X : ℂ)) • F.val 1 := by
  let c := ν X + (P.rho X : ℂ)
  have horbit (t : ℝ) : F.val ((R.exp (t • P.splitLieMap X))⁻¹ * 1) =
      Complex.exp ((t : ℂ) * c) • F.val 1 := by
    have h := F.property.2 1 1 (-(t • X)) 1
    rw [P.coverA_id] at h
    change F.val (1 * 1 * R.exp (P.splitLieMap (-(t • X))) * 1) = _ at h
    rw [one_mul, one_mul, mul_one, map_neg, map_smul, R.exp_neg] at h
    rw [mul_one, h]
    simp only [map_neg, map_smul, Complex.ofReal_neg, ← neg_add_rev, neg_neg, inv_one,
      map_one, one_apply_eq_self]
    congr 2
    rw [Complex.real_smul]
    simp [c, mul_add, add_comm]
  have hs : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp)
  have h := hasDerivAt_ind_compact σ ν (P.splitLieMap X) F 1
  simp only [Subgroup.coe_one, horbit] at h
  exact h.unique (hs.smul_const (F.val 1))

theorem indDerivative_nil_one {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ P.nilradical) (F : I ν) :
    (indDerivative σ ν X F).val 1 = 0 := by
  have horbit (t : ℝ) : F.val ((R.exp (t • X))⁻¹ * 1) = F.val 1 := by
    have hn : (R.exp (t • X))⁻¹ ∈ radical P := by
      rw [radical, P.coverN_id]
      exact P.nilradicalSubgroup.inv_mem (P.exp_mem_nilradicalSubgroup (P.nilradical.smul_mem t hX))
    simpa [P.coverA_id_zero] using F.property.2 1 1 0 ⟨_, hn⟩
  have h := hasDerivAt_ind_compact σ ν X F 1
  simp only [Subgroup.coe_one, horbit] at h
  exact h.unique (hasDerivAt_const _ _)

namespace WeylLift

variable {σ ν} (w : WeylLift P Q) [MeasurableSpace w.domain] {μ : Measure w.domain}
  [BorelSpace w.domain] (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)

theorem integralMoment_derivative (e : E) (X : R.lieAlgebra) (ν : P.ComplexDual)
    (F : I (ν + δ)) :
    w.integralMoment hσ hμ (d X e) ν F +
      w.integralMoment hσ hμ e ν (indDerivative σ (ν + δ) X F) =
        (indDerivative (w.act σ) (w.parameter ν) X
          (w.integralFamily hσ hμ ν (momentMul σ ν e F))).val 1 := by
  rw [← map_indDerivative σ ν (w.act σ) (w.parameter ν) hσ (fun g => hσ (w.levi g))
    (w.integralFamily hσ hμ ν) (w.continuous_integralFamily hσ hμ ν),
    indDerivative_momentMul, map_add]
  rfl

theorem integralMoment_split (e : E) (X : Q.splitPart) (ν : P.ComplexDual) :
    w.integralMoment hσ hμ (d (Q.splitLieMap X) e) ν =
      (w.parameter ν X + (Q.rho X : ℂ)) • w.integralMoment hσ hμ e ν -
        (w.integralMoment hσ hμ e ν).comp (indDerivative σ (ν + δ) (Q.splitLieMap X)) := by
  apply LinearMap.ext
  intro F
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, eq_sub_iff_add_eq,
    integralMoment_derivative, indDerivative_split_one]
  rfl

theorem integralMoment_nil (e : E) {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ Q.nilradical)
    (ν : P.ComplexDual) :
    w.integralMoment hσ hμ (d X e) ν =
      -((w.integralMoment hσ hμ e ν).comp (indDerivative σ (ν + δ) X)) := by
  apply LinearMap.ext
  intro F
  rw [LinearMap.neg_apply, LinearMap.comp_apply, eq_neg_iff_add_eq_zero,
    integralMoment_derivative, indDerivative_nil_one _ _ hX]

end WeylLift
end Endoscopy.GenericIntertwining.SmoothModel
end Langlands
