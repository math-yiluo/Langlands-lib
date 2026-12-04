import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialHaarMeasure
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Normalizing an exponential Haar density by a bilinear form -/

noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Topology NNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
  [MeasurableSpace G]

local notation "d" => Module.finrank ℝ 𝔤

/-- The box of side `2ε` in the given basis, mapped by the exponential. -/
def exponentialBox {m : ℕ} (b : Module.Basis (Fin m) ℝ 𝔤) (ε : ℝ) : Set G :=
  (h.expG ∘ b.equivFun.symm) '' ball (0 : Fin m → ℝ) ε

/-- The normalized Haar mass of shrinking exponential boxes is given by the
square root of the absolute Gram determinant, with one common scale. -/
def HasExponentialDensity (μ : Measure G) (B : LinearMap.BilinForm ℝ 𝔤) (c : ℝ) : Prop :=
  ∀ b : Module.Basis (Fin d) ℝ 𝔤,
    Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|))

theorem HasExponentialDensity.tendsto_basis {μ : Measure G} {B : LinearMap.BilinForm ℝ 𝔤}
    {c : ℝ} (hμ : h.HasExponentialDensity μ B c) {m : ℕ} (b : Module.Basis (Fin m) ℝ 𝔤) :
    Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b ε) / (2 * ε) ^ m)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|)) := by
  have hm : m = d := by simpa using (Module.finrank_eq_card_basis b).symm
  subst m
  exact hμ b

private theorem sqrt_abs_det_toMatrix (B : LinearMap.BilinForm ℝ 𝔤)
    (b b' : Module.Basis (Fin d) ℝ 𝔤) :
    Real.sqrt |(LinearMap.BilinForm.toMatrix b' B).det| =
      |(b'.equivFun.symm.trans b.equivFun).toLinearMap.det| * Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det| := by
  let e := b'.equivFun.symm.trans b.equivFun
  have he : b.toMatrix b' = LinearMap.toMatrix' e.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix'_apply]
    change b.repr (b' j) i = b.equivFun (b'.equivFun.symm (Pi.single j 1)) i
    simp [Pi.single_apply]
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b b', Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, he, LinearMap.det_toMatrix']
  change Real.sqrt |e.toLinearMap.det * (LinearMap.BilinForm.toMatrix b B).det * e.toLinearMap.det| = _
  rw [show e.toLinearMap.det * (LinearMap.BilinForm.toMatrix b B).det * e.toLinearMap.det =
    e.toLinearMap.det ^ 2 * (LinearMap.BilinForm.toMatrix b B).det by ring,
    abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Every Haar measure has a positive exponential density scale relative to
a nondegenerate real bilinear form on the Lie algebra. -/
theorem exists_hasExponentialDensity [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (B : LinearMap.BilinForm ℝ 𝔤) (hB : B.Nondegenerate) :
    ∃ c : ℝ, 0 < c ∧ h.HasExponentialDensity μ B c := by
  let b := Module.finBasis ℝ 𝔤
  have hGram : 0 < Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det| :=
    Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB))
  obtain ⟨k, hk, hlimit⟩ := h.exists_expHaarVolumeLimit μ b
  refine ⟨k / Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|, div_pos hk hGram, fun b' => ?_⟩
  have hscale : k / Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det| * Real.sqrt |(LinearMap.BilinForm.toMatrix b' B).det| =
      k * |(b'.equivFun.symm.trans b.equivFun).toLinearMap.det| := by
    rw [sqrt_abs_det_toMatrix B b b', mul_comm _ (Real.sqrt _), ← mul_assoc,
      div_mul_cancel₀ _ hGram.ne']
  rw [hscale]
  exact hlimit b'

variable {h} in
theorem HasExponentialDensity.nnreal_smul {μ : Measure G} {B : LinearMap.BilinForm ℝ 𝔤}
    {c : ℝ} (hc : h.HasExponentialDensity μ B c) (a : ℝ≥0) :
    h.HasExponentialDensity (a • μ) B ((a : ℝ) * c) := by
  intro b
  simpa only [measureReal_nnreal_smul_apply, mul_assoc, mul_div_assoc] using
    (tendsto_const_nhds (x := (a : ℝ))).mul (hc b)

/-- Rescaling Haar gives exponential density with scale one. -/
theorem exists_normalizedExponentialHaar [BorelSpace G]
    (B : LinearMap.BilinForm ℝ 𝔤) (hB : B.Nondegenerate) :
    ∃ μ : Measure G, IsHaarMeasure μ ∧ h.HasExponentialDensity μ B 1 := by
  letI : LocallyCompactSpace G := h.locallyCompactSpace
  let μ : Measure G := haar
  letI : IsHaarMeasure μ := inferInstanceAs (IsHaarMeasure (haar : Measure G))
  obtain ⟨c, hc, hμ⟩ := h.exists_hasExponentialDensity μ B hB
  let a := Real.toNNReal c⁻¹
  have ha : (a : ℝ) = c⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)
  have ha0 : a ≠ 0 := by
    intro he
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
    exact (inv_ne_zero hc.ne') (ha ▸ h)
  refine ⟨a • μ, IsHaarMeasure.nnreal_smul (μ := μ) ha0, ?_⟩
  simpa only [ha, inv_mul_cancel₀ hc.ne'] using hμ.nnreal_smul a

/-- A fixed positive scale for a nondegenerate density determines the Haar measure. -/
theorem eq_of_hasExponentialDensity [BorelSpace G] {μ ν : Measure G}
    [IsHaarMeasure μ] [IsHaarMeasure ν] {B : LinearMap.BilinForm ℝ 𝔤}
    (hB : B.Nondegenerate) {c : ℝ} (hc : 0 < c)
    (hμ : h.HasExponentialDensity μ B c) (hν : h.HasExponentialDensity ν B c) : ν = μ := by
  let : LocallyCompactSpace G := h.locallyCompactSpace
  let : SecondCountableTopology G := secondCountableTopology_subgroup G
  let a := haarScalarFactor ν μ
  have he : ν = a • μ := isMulLeftInvariant_eq_smul ν μ
  let b := Module.finBasis ℝ 𝔤
  let v := Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|
  have hv : 0 < v := Real.sqrt_pos.2
    (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB))
  have hscaled : h.HasExponentialDensity ν B ((a : ℝ) * c) := by
    rw [he]
    exact hμ.nnreal_smul a
  have hlimit : (a : ℝ) * c * v = c * v := tendsto_nhds_unique (hscaled b) (hν b)
  have ha : a = 1 := by
    apply NNReal.coe_injective
    change (a : ℝ) = 1
    apply mul_right_cancel₀ (mul_pos hc hv).ne'
    rwa [one_mul, ← mul_assoc]
  simpa only [ha, one_smul] using he

end Langlands.LinearLieGroup.IsExpLieAlgebra
