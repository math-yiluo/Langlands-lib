import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Geometry.Manifold.LinearLieGroup.NormalizedExponentialDensity
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Unimodularity from an adjoint-invariant trace density -/

noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped NNReal Topology

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)

local instance : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸

private def conjugationLinearEquiv (g : 𝔸ˣ) : 𝔸 ≃ₗ[ℝ] 𝔸 :=
  (Units.mulLeftLinearEquiv ℝ 𝔸 g).trans (Units.mulRightLinearEquiv ℝ g⁻¹)

include h in
private theorem mem_lie_of_conjugation (g : G) {X : 𝔸} (hX : X ∈ 𝔤) :
    conjugationLinearEquiv g.val X ∈ 𝔤 := by
  have hX' : X ∈ lieAlgebra G := by
    rw [← h.coe_eq_lieAlgebra]
    exact hX
  change ∀ t : ℝ, expUnit 𝔸 (t • X) ∈ G at hX'
  change conjugationLinearEquiv g.val X ∈ (𝔤 : Set 𝔸)
  rw [h.coe_eq_lieAlgebra]
  intro t
  have hs : t • (conjugationLinearEquiv g.val X) =
      (g.val : 𝔸) * (t • X) * ((g.val⁻¹ : 𝔸ˣ) : 𝔸) := by
    change t • ((g.val : 𝔸) * X * ((g.val⁻¹ : 𝔸ˣ) : 𝔸)) = _
    rw [mul_smul_comm, smul_mul_assoc]
  have he : expUnit 𝔸 (t • conjugationLinearEquiv g.val X) =
      g.val * expUnit 𝔸 (t • X) * g.val⁻¹ := by
    apply Units.ext
    change NormedSpace.exp (t • conjugationLinearEquiv g.val X) =
      (g.val : 𝔸) * NormedSpace.exp (t • X) * ((g.val⁻¹ : 𝔸ˣ) : 𝔸)
    rw [hs, NormedSpace.exp_units_conj]
  rw [he]
  exact G.mul_mem (G.mul_mem g.property (hX' t)) (G.inv_mem g.property)

/-- Conjugation of the ambient algebra restricts to a real linear
equivalence of the exponential Lie algebra. -/
def adjoint (g : G) : 𝔤 ≃ₗ[ℝ] 𝔤 := by
  let e := conjugationLinearEquiv g.val
  refine e.ofSubmodules 𝔤 𝔤 ?_
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact mem_lie_of_conjugation h g hY
  · intro hX
    refine ⟨conjugationLinearEquiv (g⁻¹ : G).val X, mem_lie_of_conjugation h g⁻¹ hX, ?_⟩
    let a : 𝔸ˣ := g.val
    change (a : 𝔸) * ((a⁻¹ : 𝔸ˣ).val * X * (a : 𝔸)) * (a⁻¹ : 𝔸ˣ).val = X
    calc
      _ = ((a : 𝔸) * (a⁻¹ : 𝔸ˣ).val) * X * ((a : 𝔸) * (a⁻¹ : 𝔸ˣ).val) := by
        simp only [mul_assoc]
      _ = X := by rw [a.mul_inv, one_mul, mul_one]

@[simp] theorem adjoint_val (g : G) (X : 𝔤) :
    (h.adjoint g X : 𝔸) = (g.val : 𝔸) * (X : 𝔸) * ((g.val⁻¹ : 𝔸ˣ) : 𝔸) :=
  rfl

private def conjugationContinuousMulEquiv (g : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private theorem conjugation_expG (g : G) (X : 𝔤) :
    conjugationContinuousMulEquiv g (h.expG X) = h.expG (h.adjoint g X) := by
  apply Subtype.ext
  apply Units.ext
  change (g.val : 𝔸) * NormedSpace.exp (X : 𝔸) * ((g.val⁻¹ : 𝔸ˣ) : 𝔸) =
    NormedSpace.exp (h.adjoint g X : 𝔸)
  rw [h.adjoint_val, NormedSpace.exp_units_conj]

local notation "d" => Module.finrank ℝ 𝔤

private theorem image_exponentialBox (g : G) (b : Module.Basis (Fin d) ℝ 𝔤) (ε : ℝ) :
    conjugationContinuousMulEquiv g '' h.exponentialBox b ε =
      h.exponentialBox (b.map (h.adjoint g)) ε := by
  unfold exponentialBox
  rw [← image_comp]
  apply EqOn.image_eq
  intro x _
  simp only [Function.comp_apply, Module.Basis.map_equivFun, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, conjugation_expG]

section RegularMeasure

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [Regular μ]

/-- If the adjoint action preserves a nondegenerate real bilinear form, a
regular left Haar measure is right invariant. -/
theorem isMulRightInvariant_of_adjointPreserves
    (B : LinearMap.BilinForm ℝ 𝔤) (hB : B.Nondegenerate)
    (hpres : ∀ (g : G) (X Y : 𝔤), B (h.adjoint g X) (h.adjoint g Y) = B X Y) :
    IsMulRightInvariant μ := by
  letI : LocallyCompactSpace G := h.locallyCompactSpace
  obtain ⟨c, hc, hμ⟩ := h.exists_hasExponentialDensity μ B hB
  let b := Module.finBasis ℝ 𝔤
  let v : ℝ := c * Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|
  have hv : 0 < v := mul_pos hc (Real.sqrt_pos.2 (abs_pos.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)))
  have hφ (g : G) : Measure.map (conjugationContinuousMulEquiv g) μ = μ := by
    let φ := conjugationContinuousMulEquiv g
    let a := mulEquivHaarChar φ
    let b' := b.map (h.adjoint g)
    have hGram : LinearMap.BilinForm.toMatrix b' B = LinearMap.BilinForm.toMatrix b B := by
      ext i j
      simpa only [LinearMap.BilinForm.toMatrix_apply, b', Module.Basis.map_apply] using
        hpres g (b i) (b j)
    have hvol (ε : ℝ) :
        μ.real (h.exponentialBox b' ε) = (a : ℝ) * μ.real (h.exponentialBox b ε) := by
      rw [← image_exponentialBox h g b ε]
      let e := φ.toHomeomorph.toMeasurableEquiv
      have hcomap : μ.comap e (h.exponentialBox b ε) =
          μ (φ '' h.exponentialBox b ε) := e.measurableEmbedding.comap_apply _ _
      change (μ (φ '' h.exponentialBox b ε)).toReal = _
      rw [← hcomap, ← measureReal_def]
      have he : μ.comap e = a • μ := (mulEquivHaarChar_smul_eq_comap μ φ).symm
      rw [he, measureReal_nnreal_smul_apply]
    have hlim : Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b' ε) / (2 * ε) ^ d)
        (𝓝[>] 0) (𝓝 v) := by
      simpa only [hGram] using hμ b'
    have hlim' : Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b' ε) / (2 * ε) ^ d)
        (𝓝[>] 0) (𝓝 ((a : ℝ) * v)) := by
      simpa only [hvol, mul_div_assoc] using (tendsto_const_nhds (x := (a : ℝ))).mul (hμ b)
    have ha : a = 1 :=
      NNReal.coe_injective (mul_right_cancel₀ hv.ne'
        ((tendsto_nhds_unique hlim' hlim).trans (one_mul v).symm))
    have hm := mulEquivHaarChar_smul_map μ φ
    change a • μ.map φ = μ at hm
    rwa [ha, one_smul] at hm
  constructor
  intro g
  have hleft : Measurable (fun x : G => g * x) := (continuous_const.mul continuous_id).measurable
  have hconj : Measurable (conjugationContinuousMulEquiv g⁻¹ : G → G) :=
    (conjugationContinuousMulEquiv g⁻¹).continuous.measurable
  have he : (fun x : G => x * g) =
      (fun x : G => g * x) ∘ conjugationContinuousMulEquiv g⁻¹ := by
    funext x
    change x * g = g * (g⁻¹ * x * (g⁻¹)⁻¹)
    simp [mul_assoc]
  rw [he, ← map_map hleft hconj, hφ g⁻¹, map_mul_left_eq_self]

end RegularMeasure

variable [MeasurableSpace G] [BorelSpace G]

/-- Existence of two-sided Haar with exponential density prescribed by a
nondegenerate adjoint-invariant real bilinear form. -/
def NormalizedInvariantHaarStatement
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤) [MeasurableSpace G]
    [BorelSpace G] : Prop :=
  ∀ (B : LinearMap.BilinForm ℝ 𝔤), B.Nondegenerate →
    (∀ (g : G) (X Y : 𝔤), B (h.adjoint g X) (h.adjoint g Y) = B X Y) →
    ∃ μ : Measure G, IsHaarMeasure μ ∧ IsMulRightInvariant μ ∧ h.HasExponentialDensity μ B 1

theorem exists_normalizedInvariantHaar : h.NormalizedInvariantHaarStatement := by
  intro B hB hpres
  obtain ⟨η, hη, hdensity⟩ := h.exists_normalizedExponentialHaar B hB
  letI : IsHaarMeasure η := hη
  letI : LocallyCompactSpace G := h.locallyCompactSpace
  letI : SecondCountableTopology G := secondCountableTopology_subgroup G
  letI : η.Regular := inferInstance
  exact ⟨η, hη, h.isMulRightInvariant_of_adjointPreserves η B hB hpres, hdensity⟩

end Langlands.LinearLieGroup.IsExpLieAlgebra
