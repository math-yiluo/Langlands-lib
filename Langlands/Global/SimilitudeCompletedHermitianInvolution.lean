import Langlands.Global.SimilitudeCompletedHermitianChart

/-! # The involution on completed Hermitian coefficients -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.GroupScheme.HermitianMatrix
open scoped NumberField TensorProduct Langlands.Shimura.AlgebraInvolution
  Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "Kv" v:max => FiniteCompletion ℚ v
local notation "O" v:max => adicCompletionIntegers ℚ v
local notation "S" v:max E:max => O v ⊗[𝓞 ℚ] (𝓞 E)
local notation "Lv" v:max E:max => (S v E) ⊗[O v] Kv v

private local instance (priority := high) (v : Global.FinitePlace ℚ) : Algebra ℚ (Kv v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

section Order

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]

/-- Completion of a stable order preserves its stability under the extended
algebra involution. -/
theorem baseChange_mem_localCompletedOrder (σ : AlgebraInvolution ℚ B)
    {Λ : Subring B} (hΛ : σ.IsStableOrder Λ) (v : Global.FinitePlace ℚ)
    {x : Kv v ⊗[ℚ] B} (hx : x ∈ localCompletedOrder Λ v) :
    σ.baseChange (Kv v) x ∈ localCompletedOrder Λ v := by
  let Af := FiniteAdeles ℚ
  let : TopologicalSpace (Af ⊗[ℚ] B) := moduleTopology Af _
  let : IsTopologicalRing (Af ⊗[ℚ] B) := IsModuleTopology.isTopologicalRing Af _
  let σf := σ.baseChange Af
  have hσf : Continuous σf := IsModuleTopology.continuous_of_linearMap σf.linear
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨σf y, ?_, ?_⟩
  · change y ∈ (finiteAdelicOrder Λ : Set (Af ⊗[ℚ] B)) at hy
    change σf y ∈ (finiteAdelicOrder Λ : Set (Af ⊗[ℚ] B))
    rw [coe_finiteAdelicOrder] at hy ⊢
    apply map_mem_closure hσf hy
    rintro u ⟨b, hb, rfl⟩
    exact ⟨σ b, hΛ.stable b hb, rfl⟩
  · exact σ.changeCoefficients_involution (finiteEvaluation v) y

end Order

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  (σ : AlgebraInvolution ℚ B) (v : Global.FinitePlace ℚ) {n : ℕ}

local notation "E₀" => RationalCenter B

private def centerRingEquiv : E₀ ≃+* E₀ where
  toFun := σ.centerRestriction
  invFun := σ.centerRestriction
  left_inv := σ.centerRestriction.apply_apply
  right_inv := σ.centerRestriction.apply_apply
  map_add' := σ.centerRestriction.apply_add
  map_mul' x y := by rw [σ.centerRestriction.apply_mul, mul_comm]

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra

private def centerEquiv : E₀ ≃ₐ[ℚ] E₀ :=
  (centerRingEquiv σ).toRatAlgEquiv

/-- The centre involution on the completed integral coefficient tensor. -/
def completedHermitianCoefficientEquiv : S v E₀ ≃ₐ[O v] S v E₀ :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : O v ≃ₐ[O v] O v)
    (RingOfIntegers.mapAlgEquiv (centerEquiv σ))

theorem completedHermitianCoefficientEquiv_involutive :
    Function.Involutive (completedHermitianCoefficientEquiv σ v) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change (a ⊗ₜ[𝓞 ℚ] RingOfIntegers.mapAlgEquiv (centerEquiv σ)
      (RingOfIntegers.mapAlgEquiv (centerEquiv σ) b)) = a ⊗ₜ[𝓞 ℚ] b
    congr 1
    exact RingOfIntegers.ext ((centerRingEquiv σ).left_inv (b : E₀))
  | add z w hz hw => simp only [map_add, hz, hw]

variable {v} (φ : PlaceCharts (RationalCenter B) B v n)

local notation "C" => completedHermitianMatrixChart φ
local notation "hCoef" => completedHermitianCoefficientEquiv_involutive σ v

private theorem genericFiberEquiv_tmul (a : O v) (b : 𝓞 E₀) (t : Kv v)
    (w : FinitePlacesAbove E₀ v) :
    IntegralTensor.genericFiberEquiv (L := E₀) v ((a ⊗ₜ[𝓞 ℚ] b) ⊗ₜ[O v] t) w =
      FiniteExtension.completionMap v w.1 (t * (a : Kv v)) *
        algebraMap E₀ (w.1.adicCompletion E₀) (b : E₀) := by
  change (IntegralModelFieldTensor.tensorEquiv v)
    ((Algebra.TensorProduct.cancelBaseChange (𝓞 ℚ) (O v) (Kv v) (Kv v) (𝓞 E₀))
      (t ⊗ₜ[O v] (a ⊗ₜ[𝓞 ℚ] b))) w = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, IntegralModelFieldTensor.tensorEquiv_tmul,
    Algebra.smul_def]
  change FiniteExtension.completionMap v w.1 ((a : Kv v) * t) * _ = _
  rw [mul_comm (a : Kv v) t, IsScalarTower.algebraMap_apply (𝓞 E₀) E₀]

set_option maxHeartbeats 600000 in
private theorem completedHermitianMatrixChart_scalar_tmul
    (a : O v) (b : 𝓞 E₀) (t : Kv v) :
    C ((t * (a : Kv v)) ⊗ₜ[ℚ] ((b : E₀) : B)) =
      Matrix.scalar (Fin n) ((a ⊗ₜ[𝓞 ℚ] b) ⊗ₜ[O v] t) := by
  apply Matrix.ext
  intro i j
  apply (IntegralTensor.genericFiberEquiv (L := E₀) v).injective
  funext w
  rw [completedHermitianMatrixChart_apply]
  let jv := FiniteExtension.completionMap v w.1
  let Lw := w.1.adicCompletion E₀
  change φ w (PlaceTensor.placeTensorEquiv (K := E₀) v B
    ((t * (a : Kv v)) ⊗ₜ[ℚ] ((b : E₀) : B)) w) i j = _
  rw [PlaceTensor.placeTensorEquiv_tmul]
  let r := jv (t * (a : Kv v))
  have hscalar : r ⊗ₜ[E₀] ((b : E₀) : B) =
      algebraMap Lw (Lw ⊗[E₀] B)
        (r * algebraMap E₀ Lw (b : E₀)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      mul_comm r, ← Algebra.smul_def,
      TensorProduct.smul_tmul]
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hscalar, (φ w).commutes]
  change Matrix.scalar (Fin n) (r * algebraMap E₀ Lw (b : E₀)) i j = _
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
      (genericFiberEquiv_tmul a b t w).symm
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, map_zero,
      Pi.zero_apply]

set_option maxHeartbeats 1000000 in
/-- In the completed matrix coordinates the involution acts on scalar matrices
by the extension of the centre involution. -/
theorem completedHermitianMatrixChart_involution_scalar (z : Lv v E₀) :
    C (σ.baseChange (Kv v) ((C).symm (Matrix.scalar (Fin n) z))) =
      Matrix.scalar (Fin n)
        ((RingModel.tensorInvolution hCoef (CommAlgCat.of (O v) (Kv v))).bar z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | tmul s t =>
    induction s using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      rw [← completedHermitianMatrixChart_scalar_tmul φ a b t, RingEquiv.symm_apply_apply,
        baseChange_tmul]
      exact completedHermitianMatrixChart_scalar_tmul φ a
        (RingOfIntegers.mapAlgEquiv (centerEquiv σ) b) t

end Langlands.Shimura.AlgebraInvolution
