import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealSign
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCenterNorm
import Langlands.Algebra.ReducedCharpolyRegularElements

/-! # Determinant over the embeddings extending a real chart -/
noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualForms
open Filter _root_.Topology
open scoped Classical

private theorem approx_tensor {M W : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (f : ℝ ⊗[ℚ] M →ₗ[ℝ] W) (x : ℝ ⊗[ℚ] M) :
    ∃ y : ℕ → M, Tendsto (fun j => f (1 ⊗ₜ[ℚ] y j)) atTop (𝓝 (f x)) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hz
    refine ⟨fun j => u j + v j, ?_⟩
    simpa only [TensorProduct.tmul_add, map_add] using hu.add hv
  | tmul r x =>
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto r
    have he (q : ℚ) : (1 : ℝ) ⊗ₜ[ℚ] (q • x) = (q : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] x) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Rat.smul_def, mul_one]
    refine ⟨fun j => u j • x, ?_⟩
    simp only [he, map_smul]
    have h := hu.smul (tendsto_const_nhds (x := f (1 ⊗ₜ[ℚ] x)))
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
    exact h

private theorem det_prod_of_rational {M I : Type} [AddCommGroup M] [Module ℚ M] [Fintype I]
    {n : ℕ} (f : ℝ ⊗[ℚ] M →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (g : I → ℝ ⊗[ℚ] M →ₗ[ℝ] ℂ)
    (h : ∀ x : M, (f (1 ⊗ₜ[ℚ] x)).det = ∏ i, g i (1 ⊗ₜ[ℚ] x)) (x : ℝ ⊗[ℚ] M) :
    (f x).det = ∏ i, g i x := by
  obtain ⟨y, hy⟩ := approx_tensor (f.prod (LinearMap.pi g)) x
  have h₁ : Tendsto (fun j => (f (1 ⊗ₜ[ℚ] y j)).det) atTop (𝓝 (f x).det) :=
    (continuous_id.matrix_det.tendsto _).comp hy.fst_nhds
  have h₂ : Tendsto (fun j => ∏ i, g i (1 ⊗ₜ[ℚ] y j)) atTop (𝓝 (∏ i, g i x)) :=
    ((continuous_finsetProd _ (fun i _ => continuous_apply i)).tendsto _).comp hy.snd_nhds
  simp_rw [h] at h₁
  exact tendsto_nhds_unique h₁ h₂

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open Langlands.CentralDivision
local notation "S" => D.similitudeSubfield γ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The generated field in a single real matrix chart. -/
def realComponent (τ : E →+* ℝ) : ℝ ⊗[ℚ] S →ₐ[ℝ] Mat :=
  (Pi.evalAlgHom ℝ _ τ).comp ((D.realMatrixEquiv C).toAlgHom.comp (inclusion D γ ℝ))

theorem realComponent_det (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (τ : E →+* ℝ) (x : ℝ ⊗[ℚ] S) :
    letI := D.finite
    letI := (Φ τ).toAlgebra
    (realComponent D γ C τ x).det = ∏ i : (S) →ₐ[K] ℂ, realEmbedding i.toRingHom x := by
  let := D.finite
  let := (Φ τ).toAlgebra
  apply det_prod_of_rational (realComponent D γ C τ).toLinearMap
    (fun i : (S) →ₐ[K] ℂ => (realEmbedding i.toRingHom).toLinearMap)
  intro y
  let := D.central
  let := D.simple
  let := D.similitudeSubfieldField γ hD
  let := τ.toAlgebra
  have hK : Module.finrank K S = reducedDegree K A := by
    let := D.divisionRingOfIsDivision hD
    let a := (D.rationalInvolution.underlyingUnit γ : A)
    have hx : Module.finrank K S = (minpoly K a).natDegree :=
      residueGeneratorSubalgebra_finrank K A a
    rw [hx, minpoly_eq_reducedCharpoly_of_separable a hreg, reducedCharpoly_natDegree]
  have hd : reducedDegree K A = n := by
    change Nat.sqrt (Module.finrank K A) = n
    rw [D.dimension, pow_two, Nat.sqrt_eq]
  have hc : (reducedCharpoly K A ((S).val y)).map (algebraMap K ℂ) =
      (realComponent D γ C τ (1 ⊗ₜ[ℚ] y)).charpoly := by
    change _ = ((D.realMatrixEquiv C (inclusion D γ ℝ (1 ⊗ₜ[ℚ] y))) τ).charpoly
    rw [inclusion_tmul, CentralSimpleUnitaryData.realMatrixEquiv,
      HarrisSignatureCharts.realMatrixEquiv_tmul]
    exact FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
      (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) y.val
  simp only [AlgHom.toLinearMap_apply, realEmbedding_tmul, Complex.ofReal_one, one_mul,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [Matrix.det_eq_sign_charpoly_coeff, ← hc, Polynomial.coeff_map,
    reducedCharpoly_coeff_zero, reducedNorm_eq_field_norm K A (S).val hK,
    hd, Fintype.card_fin, map_mul, map_pow, map_neg, map_one,
    Algebra.norm_eq_prod_embeddings, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
