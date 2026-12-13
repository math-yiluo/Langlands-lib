import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeSquares
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutantProof
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeCentralizerAlgebra
import Langlands.Algebra.NumberFieldSumSqProof
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! # The real class determines a sign for the new polarization -/

noncomputable section

open NumberField NumberField.InfinitePlace Langlands.CentralSimple
open Langlands.GroupScheme.SU3Root
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem positive_of_real_norm {H M : Type} [Field H] [NumberField H]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra H M] [Algebra ℚ M]
    [Algebra.IsQuadraticExtension H M] (c : M →ₐ[ℚ] M)
    (hc : ∀ x, c x = conjugation H M x) (b : H) (a : ℝ) (z : ℝ ⊗[ℚ] M)
    (he : (1 : ℝ) ⊗ₜ[ℚ] (1 : M) = a • (((1 : ℝ) ⊗ₜ[ℚ] algebraMap H M b) *
      Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) c z * z))
    (σ : H →+* ℝ) : 0 < a * σ b := by
  let : Algebra H ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let φ := (IsAlgClosed.lift : M →ₐ[H] ℂ).toRingHom
  have hφ (x : H) : φ (algebraMap H M x) = ↑(σ x) :=
    (IsAlgClosed.lift : M →ₐ[H] ℂ).commutes x
  have hr : IsRamified H (mk φ) := by
    apply isRamified_iff.mpr
    refine ⟨IsTotallyComplex.isComplex _, ?_⟩
    rw [comap_mk, isReal_mk_iff, ComplexEmbedding.isReal_iff]
    exact RingHom.ext fun x => by
      rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, hφ, Complex.conj_ofReal]
  obtain ⟨u, hu⟩ := exists_isConj_of_isRamified hr
  have hu' := conjugation_unique H M u ((ComplexEmbedding.isConj_ne_one_iff hu).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal φ))
  have hp (x : M) : φ (c x) = conj (φ x) := by
    rw [hc, ← hu']
    exact hu.eq x
  let j : (ℝ ⊗[ℚ] M) →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (Algebra.ofId ℝ ℂ)
    φ.toRatAlgHom (fun _ _ => Commute.all _ _)
  have jt (r : ℝ) (x : M) : j (r ⊗ₜ[ℚ] x) = ↑r * φ x := by
    exact Algebra.TensorProduct.lift_tmul ..
  have hj (w : ℝ ⊗[ℚ] M) :
      j (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) c w) = conj (j w) := by
    induction w using TensorProduct.inductionOn with
    | tmul r x => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        jt, hp, map_mul, Complex.conj_ofReal]
    | add x y hx hy => simp only [map_add, hx, hy]
  have he' := congrArg j he
  rw [map_smul, map_mul, map_mul, jt, jt, hj, hφ, map_one, Complex.ofReal_one,
    one_mul, one_mul, Complex.real_smul, mul_assoc (↑(σ b) : ℂ), Complex.conj_mul'] at he'
  have he'' : 1 = a * σ b * ‖j z‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc] using he'
  exact pos_of_mul_pos_left (he'' ▸ one_pos) (sq_nonneg _)

open private Langlands.Shimura.CentralSimpleUnitaryData.similitudeSubfieldConjugation
  Langlands.Shimura.CentralSimpleUnitaryData.similitudeSubfieldConjugation_ne_one
  Langlands.Shimura.CentralSimpleUnitaryData.similitudeSubfieldFixed_quadratic from
  Langlands.Shimura.PEL.HarrisKottwitzSimilitudeCentralizerAlgebra

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (γ : D.rationalInvolution.similitudes)
  (hD : D.IsDivision)
local notation "S" => D.similitudeSubfield γ
local notation "H" => D.similitudeSubfieldFixed γ hD

theorem harrisKottwitzVirtualChangeSquares :
    HarrisKottwitzVirtualChangeSquaresStatement D γ hD := by
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let := D.finite
  let : NumberField S := NumberField.of_module_finite K S
  let : IsTotallyComplex S := isTotallyComplex_of_algebra K S
  let := D.similitudeSubfieldFixed_quadratic γ hD
  intro hreg b he
  obtain ⟨a, z, hz⟩ := harrisKottwitzVirtualChangeCommutant D γ hD hreg ℝ b 1 he
  let x : H := ⟨b.val.val, (mem_unitaryEmbeddingFixedField _ _).mpr (Subtype.ext b.property)⟩
  have hc (y : S) : VirtualChange.conjugation D γ hD y = conjugation H S y :=
    DFunLike.congr_fun (conjugation_unique H S _ (D.similitudeSubfieldConjugation_ne_one γ hD)) y
  let : Algebra ℚ S := (S).algebra'
  have hp := positive_of_real_norm (VirtualChange.conjugation D γ hD) hc x a.val z.val hz
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha
  · refine ⟨-x, Or.inr rfl, Langlands.numberFieldSumSq H (-x) ?_⟩
    intro σ
    rw [map_neg, neg_pos]
    exact neg_of_mul_pos_right (hp σ) ha.le
  · exact ⟨x, Or.inl rfl, Langlands.numberFieldSumSq H x fun σ =>
      pos_of_mul_pos_right (hp σ) ha.le⟩

end Langlands.Shimura.PEL.KottwitzPointCount
