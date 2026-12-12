import Langlands.Global.SimilitudeCompletedHermitianGram
import Langlands.Global.SimilitudeOrderMatrixChart
import Langlands.Global.SimilitudeCongruenceTransport

noncomputable section

open Filter Module NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.GroupScheme.HermitianMatrix
open scoped NumberField TensorProduct Langlands.Shimura.AlgebraInvolution
  Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "Kv" v:max => FiniteCompletion ℚ v
local notation "O" v:max => adicCompletionIntegers ℚ v
local notation "Sv" v:max E:max => O v ⊗[𝓞 ℚ] (𝓞 E)
local notation "Lv" v:max E:max => (Sv v E) ⊗[O v] Kv v

private local instance (priority := high) (v : Global.FinitePlace ℚ) : Algebra ℚ (Kv v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

/-- A nonzero algebraic integer becomes a unit in the completed integral tensor
at all but finitely many rational places. -/
theorem eventually_isUnit_one_tmul_integer {E : Type} [Field E] [NumberField E]
    (a : 𝓞 E) (ha : (a : E) ≠ 0) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, IsUnit ((1 : O v) ⊗ₜ[𝓞 ℚ] a) := by
  filter_upwards [eventually_all_placesAbove (eventually_integralCoefficients (a : E)⁻¹)]
    with v hv
  rw [← isUnit_map_iff (IntegralTensor.tensorEquiv (L := E) v)]
  apply Pi.isUnit_iff.mpr
  intro w
  rw [IntegralTensor.tensorEquiv_one_tmul]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hv w⟩, Subtype.ext ?_⟩
  change algebraMap (𝓞 E) (w.1.adicCompletion E) a *
    algebraMap E (w.1.adicCompletion E) (a : E)⁻¹ = 1
  rw [IsScalarTower.algebraMap_apply (𝓞 E) E, ← _root_.map_mul, mul_inv_cancel₀ ha, _root_.map_one]

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "E₀" => RationalCenter B

private def centralRingAutomorphism : E₀ ≃+* E₀ := {
    toFun := σ.centerRestriction
    invFun := σ.centerRestriction
    left_inv := σ.centerRestriction.apply_apply
    right_inv := σ.centerRestriction.apply_apply
    map_add' := σ.centerRestriction.apply_add
    map_mul' := fun x y => (σ.centerRestriction.apply_mul x y).trans (mul_comm _ _) }

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra

private def centralIntegerConjugation : (𝓞 E₀) ≃ₐ[𝓞 ℚ] (𝓞 E₀) :=
  RingOfIntegers.mapAlgEquiv (centralRingAutomorphism σ).toRatAlgEquiv

private theorem exists_moved_central_integer (hσ : σ.IsSecondKind) :
    ∃ a : 𝓞 E₀, ((a - centralIntegerConjugation σ a : 𝓞 E₀) : E₀) ≠ 0 := by
  obtain ⟨z, hz, hmove⟩ := hσ
  by_contra! h
  have hall : (centralRingAutomorphism σ).toRatAlgEquiv.toLinearMap = LinearMap.id := by
    apply (integralBasis E₀).ext
    intro j
    rw [integralBasis_apply]
    exact (sub_eq_zero.mp (h (RingOfIntegers.basis E₀ j))).symm
  exact hmove (congrArg (fun f : E₀ →ₗ[ℚ] E₀ => (f ⟨z, hz⟩ : B)) hall)

/-- A unit difference for the completed coefficient involution exists cofinitely. -/
theorem eventually_completedHermitian_unit_difference (hσ : σ.IsSecondKind) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite,
      ∃ τ : Sv v E₀, IsUnit (τ - completedHermitianCoefficientEquiv σ v τ) := by
  obtain ⟨a, ha⟩ := exists_moved_central_integer σ hσ
  filter_upwards [eventually_isUnit_one_tmul_integer _ ha] with v hv
  refine ⟨(1 : O v) ⊗ₜ[𝓞 ℚ] a, ?_⟩
  rw [TensorProduct.tmul_sub] at hv
  exact hv

/-- Completed orders of any two full orders agree almost everywhere. -/
theorem eventually_localCompletedOrder_eq (Λ Λ' : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (hfg' : Λ'.toAddSubgroup.FG) (hspan' : Submodule.span ℚ (Λ' : Set B) = ⊤) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, localCompletedOrder Λ v = localCompletedOrder Λ' v := by
  let b := Module.finBasis ℚ B
  filter_upwards [eventually_mem_localCompletedOrder_iff_basis Λ hfg hspan b,
    eventually_mem_localCompletedOrder_iff_basis Λ' hfg' hspan' b] with v hv hv'
  exact SetLike.ext fun x => (hv x).trans (hv' x).symm

/-- The extension of a rational involution preserves any given full order
outside a finite set of places. -/
theorem eventually_baseChange_mem_localCompletedOrder (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, ∀ x ∈ localCompletedOrder Λ v,
      σ.baseChange (Kv v) x ∈ localCompletedOrder Λ v := by
  have h := integralOrder_isStableOrder σ
  filter_upwards [eventually_localCompletedOrder_eq Λ _ hfg hspan h.fg h.span] with v hv
  rw [hv]
  exact fun _ hx => baseChange_mem_localCompletedOrder σ h v hx

local notation "hCoef" v:max => completedHermitianCoefficientEquiv_involutive σ v
local notation "k" v:max => IsLocalRing.ResidueField (O v)

/-- A completed matrix chart carrying the full order to the matrix order and
the rational involution to the adjoint of an integral Hermitian form. -/
structure CompletedHermitianOrderChart (Λ : Subring B) (v : Global.FinitePlace ℚ) (n : ℕ) where
  charts : PlaceCharts (RationalCenter B) B v n
  form : Form (RingModel.coefficientInvolution (hCoef v)) (Fin n)
  order_eq : (integralMatrices (RationalCenter B) v n).comap
    (rationalCenterChartEquiv charts).toRingHom = localCompletedOrder Λ v
  adjoint_eq : ∀ x : Kv v ⊗[ℚ] B,
    let C := completedHermitianMatrixChart charts
    let H := RingModel.tensorForm (hCoef v) form (CommAlgCat.of (O v) (Kv v))
    C (σ.baseChange (Kv v) x) = H.gram.inv * Langlands.GroupScheme.HermitianMatrix.adjoint
      (RingModel.tensorInvolution (hCoef v) (CommAlgCat.of (O v) (Kv v))) (C x) * H.gram.val

variable {σ} {Λ : Subring B} {v : Global.FinitePlace ℚ} {n : ℕ}

/-- The reduction of the chart's integral Hermitian form. -/
def CompletedHermitianOrderChart.residueForm (D : σ.CompletedHermitianOrderChart Λ v n) :
    Form (RingModel.tensorInvolution (hCoef v) (CommAlgCat.of (O v) (k v))) (Fin n) :=
  RingModel.tensorForm (hCoef v) D.form (CommAlgCat.of (O v) (k v))

variable (σ)

set_option maxHeartbeats 600000 in
/-- Every full order admits completed Hermitian charts at almost all rational
finite places, for any involution of the second kind. -/
theorem eventually_completedHermitianOrderChart (hσ : σ.IsSecondKind) (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (hn : finrank (RationalCenter B) B = n * n) :
    ∀ᶠ v : Global.FinitePlace ℚ in cofinite, Nonempty (σ.CompletedHermitianOrderChart Λ v n) := by
  have : IsScalarTower ℚ (RationalCenter B) B :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Nonempty (Fin n) := by
    have hpos := Module.finrank_pos (R := RationalCenter B) (M := B)
    rw [hn] at hpos
    exact Fin.pos_iff_nonempty.mp (Nat.pos_of_mul_pos_right hpos)
  filter_upwards [eventually_completedMatrixOrder_eq Λ hfg hspan hn,
    eventually_baseChange_mem_localCompletedOrder σ Λ hfg hspan,
    eventually_completedHermitian_unit_difference σ hσ] with v horder hint hdiff
  obtain ⟨φ, hφ⟩ := horder
  obtain ⟨τ, hτ⟩ := hdiff
  have heq : RingModel.matrixOrder (R := O v) (S := Sv v E₀) (K := Kv v)
      (completedHermitianMatrixChart φ) = localCompletedOrder Λ v :=
    (matrixOrder_completedHermitianMatrixChart φ).trans hφ
  obtain ⟨H, hH⟩ := exists_completedHermitianGram σ φ (by rwa [heq]) hτ
  exact ⟨⟨φ, H, hφ, hH⟩⟩

end Langlands.Shimura.AlgebraInvolution
