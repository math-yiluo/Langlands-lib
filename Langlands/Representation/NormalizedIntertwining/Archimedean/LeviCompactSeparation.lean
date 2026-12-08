import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactInterpolation
import Langlands.Representation.CompactProductWeights

/-! # Separation by product compact tests -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.CompactProductWeights FiniteVectors

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R

private def complexScalarEmbedding (F : Type) [RCLike F] : F →+* ℂ where
  toFun := RCLike.map F ℂ
  map_one' := by simp [RCLike.map_apply]
  map_zero' := map_zero (RCLike.map F ℂ)
  map_add' := map_add (RCLike.map F ℂ)
  map_mul' x y := by
    apply Complex.ext <;>
      simp [RCLike.map_apply, RCLike.mul_re, RCLike.mul_im, Complex.mul_re, Complex.mul_im]

private def unitaryComplexRep (F : Type) [RCLike F] (n : ℕ) :
    Representation ℂ (K[n, F]) (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv'.toMonoidHom).comp
    ((complexScalarEmbedding F).mapMatrix.toMonoidHom.comp (K[n, F]).subtype)

private theorem dense_unitary_finiteWeights (n : ℕ) :
    Dense (finiteWeights (K := K[n, F]) : Set C(K[n, F], ℂ)) := by
  let : CompactSpace (K[n, F]) := compactSpace_unitaryMatrices
  refine dense_finiteWeights (unitaryComplexRep F n) (fun v => continuous_pi fun i => ?_) ?_
  · change Continuous fun k : K[n, F] =>
      ∑ j : Fin n, RCLike.map F ℂ (k.val i j) * v j
    refine continuous_finsetSum _ fun j _ => ?_
    have hentry : Continuous fun A : Matrix (Fin n) (Fin n) F => A i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact ((RCLike.map F ℂ).continuous.comp (hentry.comp continuous_subtype_val)).mul
      continuous_const
  · intro k l h
    have hmat := Matrix.toLinAlgEquiv'.injective h
    apply Subtype.ext
    ext i j
    exact (complexScalarEmbedding F).injective (congrFun (congrFun hmat i) j)

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]
  (ν : ∀ i : Fin B.length, Measure (K[B.size i, F]))
  [∀ i, IsProbabilityMeasure (ν i)] [∀ i, (ν i).IsOpenPosMeasure]

/-- Product tests with finite-translation weights detect every continuous compact Levi function. -/
theorem eq_zero_of_integral_compactProductWeight (φ : C(LeviUnitary F B, ℂ))
    (hφ : ∀ c : ∀ i, C(K[B.size i, F], ℂ), (∀ i, IsFiniteVector leftRegular (c i)) →
      (∫ q, compactProductWeight c q * φ q ∂(Measure.pi ν)) = 0)
    (x : LeviUnitary F B) : φ x = 0 := by
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ =>
    compactSpace_unitaryMatrices
  let μ := Measure.pi ν
  let L (w : C(LeviUnitary F B, ℂ)) := ∫ q, w q * φ q ∂μ
  have hInt (w : C(LeviUnitary F B, ℂ)) : Integrable (fun q => w q * φ q) μ :=
    (w.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL : Continuous L := by
    apply LipschitzWith.continuous (K := ⟨‖φ‖ * μ.real univ,
      mul_nonneg (norm_nonneg _) measureReal_nonneg⟩)
    apply LipschitzWith.of_dist_le_mul
    intro w w'
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(∫ q, w q * φ q ∂μ) - ∫ q, w' q * φ q ∂μ‖ ≤ _
    rw [← integral_sub (hInt w) (hInt w')]
    refine (norm_integral_le_of_norm_le_const (C := ‖w - w'‖ * ‖φ‖)
      (Eventually.of_forall fun q => ?_)).trans (le_of_eq ?_)
    · rw [← sub_mul, norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm (w - w') q)
        (ContinuousMap.norm_coe_le_norm φ q) (norm_nonneg _) (norm_nonneg _)
    · change _ = (‖φ‖ * μ.real univ) * ‖w - w'‖
      ring
  let D (i : Fin B.length) := (finiteWeights (K := K[B.size i, F]) : Set C(K[B.size i, F], ℂ))
  have hspan : (productWeightSpan D : Set C(LeviUnitary F B, ℂ)) ⊆ {w | L w = 0} := by
    intro a ha
    refine Submodule.span_induction (p := fun b _ => L b = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨c, hc, rfl⟩
      exact hφ c fun i => (mem_finiteWeights (c i)).mp (hc i)
    · simp [L]
    · intro w z _ _ hw hz
      simp only [L, ContinuousMap.add_apply, add_mul, integral_add (hInt w) (hInt z), hw, hz,
        zero_add]
    · intro z w _ hw
      change (∫ q, (z * w q) * φ q ∂μ) = 0
      simp_rw [mul_assoc, integral_const_mul, show (∫ q, w q * φ q ∂μ) = 0 from hw, mul_zero]
  by_contra hx
  let ε := ‖φ x‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hx)
  have hU : {q | ‖φ q - φ x‖ < ε} ∈ 𝓝 x :=
    (isOpen_lt (φ.continuous.sub continuous_const).norm continuous_const).mem_nhds (by simpa)
  obtain ⟨a, ha, hsupp, h1, hnorm⟩ :=
    exists_productBump ν D (fun i => dense_unitary_finiteWeights (B.size i)) x hU
  have hzero : (∫ q, a q * φ q ∂μ) = 0 :=
    closure_minimal hspan (isClosed_eq hL continuous_const) ha
  have haI : Integrable a μ := a.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (∫ q : LeviUnitary F B, a q ∂μ) = 1 at h1
  change (∫ q : LeviUnitary F B, ‖a q‖ ∂μ) = 1 at hnorm
  have hdiff : (∫ q, a q * (φ q - φ x) ∂μ) = -φ x := by
    simp only [mul_sub, integral_sub (hInt a) (haI.mul_const _), hzero, integral_mul_const,
      h1, one_mul, zero_sub]
  have hle : ‖φ x‖ ≤ ε := calc
    _ = ‖∫ q, a q * (φ q - φ x) ∂μ‖ := by rw [hdiff, norm_neg]
    _ ≤ ∫ q, ‖a q‖ * ε ∂μ := by
      have hI : Integrable (fun q => a q * (φ q - φ x)) μ := by
        refine ((hInt a).sub (haI.mul_const (φ x))).congr (Eventually.of_forall fun q => ?_)
        exact (mul_sub (a q) (φ q) (φ x)).symm
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hI.norm (haI.norm.mul_const ε) fun q => ?_)
      rw [norm_mul]
      by_cases hq : a q = 0
      · simp [hq]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hsupp q hq)) (norm_nonneg _)
    _ = ε := by rw [integral_mul_const, hnorm, one_mul]
  dsimp [ε] at hle
  linarith [norm_pos_iff.mpr hx]

end Langlands.NormalizedIntertwining.Archimedean
