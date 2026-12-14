import Langlands.Global.HermitianLevelRow

/-! # Inverting the trace coordinates after scalar extension -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Algebra Module
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {r : ℕ} {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (c : Basis (Fin r) ℚ (rationalLevels σ)) (R : Type) [CommRing R] [Algebra ℚ R]

local notation "D" => (R ⊗[ℚ] B)

/-- The trace tuple as a linear map on the ambient algebra. -/
def traceLevelLinear : D →ₗ[R] (Fin r → R) where
  toFun := traceLevelTuple σ c R
  map_add' x y := by ext; simp only [traceLevelTuple, mul_add, map_add, Pi.add_apply]
  map_smul' k x := by ext; simp [traceLevelTuple]

variable [Module.Finite ℚ B] [IsSimpleRing B]

/-- The symmetric basis dual to the given basis under the regular trace. -/
def traceLevelBasis : Basis (Fin r) ℚ (rationalLevels σ) :=
  (Pi.basisFun ℚ (Fin r)).map (levelTraceCoordinates σ c).symm

theorem traceLevelBasis_repr (x : rationalLevels σ) (i : Fin r) :
    (traceLevelBasis σ c).repr x i = levelTraceCoordinates σ c x i := by
  simp [traceLevelBasis]

/-- Reconstruct a symmetric element from its trace coordinates. -/
def traceLevelLift : (Fin r → R) →ₗ[R] D where
  toFun v := ∑ i, v i • (1 ⊗ₜ[ℚ] (traceLevelBasis σ c i : B))
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' k v := by simp [Finset.smul_sum, mul_smul]

theorem traceLevelLift_symmetric (v : Fin r → R) :
    σ.baseChange R (traceLevelLift σ c R v) = traceLevelLift σ c R v := by
  simp only [traceLevelLift, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgebraInvolution.baseChange_tmul, show σ (traceLevelBasis σ c i : B) = _ from
    sub_eq_zero.mp (traceLevelBasis σ c i).property, LinearMap.id_apply]

theorem traceLevelLinear_lift (v : Fin r → R) :
    traceLevelLinear σ c R (traceLevelLift σ c R v) = v := by
  ext j
  change traceLevelLinear σ c R (∑ i, v i • (1 ⊗ₜ[ℚ] (traceLevelBasis σ c i : B))) j = _
  rw [map_sum, Finset.sum_apply]
  have he (i) : traceLevelLinear σ c R (1 ⊗ₜ[ℚ] (traceLevelBasis σ c i : B)) j =
      algebraMap ℚ R ((traceLevelBasis σ c).repr (traceLevelBasis σ c i) j) := by
    rw [traceLevelBasis_repr]
    exact traceLevelTuple_rational σ c R _ _
  simp [map_smul, he, Finsupp.single_apply]

theorem traceLevelLift_rational (t : rationalLevels σ) :
    traceLevelLift σ c R (fun i => algebraMap ℚ R (levelTraceCoordinates σ c t i)) =
      1 ⊗ₜ[ℚ] (t : B) := by
  have he : ∑ i, levelTraceCoordinates σ c t i • (traceLevelBasis σ c i : B) = (t : B) := by
    simp_rw [← traceLevelBasis_repr]
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg (rationalLevels σ).subtype ((traceLevelBasis σ c).sum_repr t)
  conv_rhs => rw [← he, TensorProduct.tmul_sum]
  change (∑ i, algebraMap ℚ R (levelTraceCoordinates σ c t i) • (1 ⊗ₜ[ℚ] (traceLevelBasis σ c i : B) : D)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_smul, TensorProduct.tmul_smul]

theorem traceLevelLift_add_adjoint (x : D) :
    traceLevelLift σ c R (traceLevelLinear σ c R (x + σ.baseChange R x)) = x + σ.baseChange R x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(σ.baseChange R).apply_add, add_add_add_comm, map_add, map_add, hx, hy]
  | tmul k x =>
    let t : rationalLevels σ := ⟨x + σ x, by
      change σ (x + σ x) - (x + σ x) = 0
      rw [σ.apply_add, σ.apply_apply, add_comm, sub_self]⟩
    have he : traceLevelLinear σ c R (1 ⊗ₜ[ℚ] (t : B)) =
        fun i => algebraMap ℚ R (levelTraceCoordinates σ c t i) :=
      funext (traceLevelTuple_rational σ c R t)
    have hk : k ⊗ₜ[ℚ] (x + σ x) = k • (1 ⊗ₜ[ℚ] (t : B) : D) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [AlgebraInvolution.baseChange_tmul, ← TensorProduct.tmul_add, hk, map_smul, he,
      map_smul, traceLevelLift_rational]

theorem traceLevelLift_of_symmetric {x : D} (h : σ.baseChange R x = x) :
    traceLevelLift σ c R (traceLevelLinear σ c R x) = x := by
  have he := traceLevelLift_add_adjoint σ c R ((2 : ℚ)⁻¹ • x)
  rwa [LinearMap.map_smul_of_tower, h, ← smul_add, ← two_smul ℚ x, inv_smul_smul₀ two_ne_zero] at he

local notation "A" => (ℝ ⊗[ℚ] B)
local notation "τ" => σ.baseChange ℝ

/-- In the adjoint product coordinate, the level is the symmetric sum and
the skew coordinate is half the skew difference. -/
def realLevelSkewEquiv : ((Fin r → ℝ) × σ.realSkew) ≃ₗ[ℝ] A where
  toFun p := (2 : ℝ)⁻¹ • traceLevelLift σ c ℝ p.1 + (p.2 : A)
  invFun x := (traceLevelLinear σ c ℝ (x + τ x),
    ⟨(2 : ℝ)⁻¹ • (x - τ x), by
      change τ _ = -_
      rw [AlgebraInvolution.apply_smul, map_sub, AlgebraInvolution.apply_apply, ← smul_neg, neg_sub]⟩)
  left_inv p := by
    have h : τ (p.2 : A) = -(p.2 : A) := p.2.property
    have hhalf (x : A) : (2 : ℝ)⁻¹ • (x + x) = x := by
      rw [← two_smul ℝ x, inv_smul_smul₀ two_ne_zero]
    apply Prod.ext
    · dsimp only
      rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_smul, traceLevelLift_symmetric,
        h, add_add_add_comm, add_neg_cancel, add_zero, ← smul_add, hhalf, traceLevelLinear_lift]
    · apply Subtype.ext
      dsimp only
      rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_smul, traceLevelLift_symmetric,
        h, add_sub_add_left_eq_sub, sub_neg_eq_add, hhalf]
  right_inv x := by
    dsimp only
    rw [traceLevelLift_add_adjoint, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x,
      inv_smul_smul₀ two_ne_zero]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Submodule.coe_add]
    abel
  map_smul' k x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_add, smul_comm (2 : ℝ)⁻¹ k]

theorem realLevelSkewEquiv_apply (v : Fin r → ℝ) (w : σ.realSkew) :
    realLevelSkewEquiv σ c (v,w) = (2 : ℝ)⁻¹ • traceLevelLift σ c ℝ v + (w : A) := rfl

end Langlands.Global.WeilSiegel
