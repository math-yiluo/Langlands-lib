import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.CompactUniformFaceCoefficientLimit
import Langlands.Representation.RealReductive.ContractingFaceRayCoefficient
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Opposite nilradical annihilation for normalized face limits -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Langlands.RealReductive.CoefficientExpansion

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

private theorem tendsto_normalizedFaceTranslateSample_zero (f : G → ℂ)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
    (H : P.splitPart) (μ : P.ComplexDual) (hμ : (μ H).re = 0)
    (d : ℕ) {S : Finset ℝ} (weight : S → ℂ)
    (h : Tendsto (normalizedFaceValue f a H) atTop (𝓝 0)) :
    Tendsto (normalizedFaceTranslateSample f a H μ d weight) atTop (𝓝 0) := by
  let term (j : S) (t : ℝ) :=
    Complex.exp (-μ H * (t : ℂ)) * (weight j *
      (normalizedFaceValue f a H (t + j.val) / (↑(t + j.val) : ℂ) ^ d))
  have hterm (j : S) : Tendsto (term j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv := (h.comp (tendsto_atTop_add_const_right atTop j.val tendsto_id)).norm
    rw [norm_zero] at hv
    have hupper : ∀ᶠ t : ℝ in atTop, ‖term j t‖ ≤ ‖weight j‖ * ‖normalizedFaceValue f a H (t + j.val)‖ := by
      filter_upwards [eventually_ge_atTop (1 - j.val)] with t ht
      have h₁ : 1 ≤ t + j.val := by linarith
      have hexp : ‖Complex.exp (-μ H * (t : ℂ))‖ = 1 := by
        simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, hμ, neg_zero,
          Complex.ofReal_re, zero_mul, Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero]
      simp only [term, norm_mul, norm_div, norm_pow, hexp, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans h₁)]
      exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (one_le_pow₀ h₁)) (norm_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, id_eq, mul_zero] using hv.const_mul ‖weight j‖)
      (Eventually.of_forall fun _ => norm_nonneg _) hupper
  have hsum := tendsto_finsetSum (Finset.univ : Finset S) (fun j _ => hterm j)
  change Tendsto (fun t => normalizedFaceTranslateSample f a H μ d weight t) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero, term, normalizedFaceTranslateSample, Finset.mul_sum] using hsum

/-- Every pointwise limit of a common normalized face sampling family for a
tempered representation annihilates the opposite nilradical on source vectors. -/
def TemperedFaceOppositeNilradicalStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} → R.IsInnerType →
  ∀ (_hmin : P₀.IsMinimal) (h : P₀.StandardFace P)
    (H : P.splitPart), H ∈ P.openPositiveChamber → h.inclusion H ∈ P₀.closedPositiveChamber →
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (μG : Measure R.zeroGroup), μG.IsHaarMeasure →
      ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary → IsTempered R π μG →
        ∀ (x : harishChandraSpace R π.toFrechet) (μ : P.ComplexDual), (μ H).re = 0 →
          ∀ (d : ℕ) (S : Finset ℝ) (weight : S → ℂ),
            let V := harishChandraSpace R π.toFrechet
            ∀ L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
              (∀ y m, Tendsto (fun t => normalizedFaceHarishChandraSample π x.val H μ d weight t y m)
                atTop (𝓝 (L y m))) →
              ∀ (X : R.lieAlgebra), (X : 𝔸) ∈ P.oppositeNilradical →
                ∀ y, L (harishChandraRealDerivative R π.toFrechet X y) = 0

set_option maxHeartbeats 600000 in
theorem temperedFaceOppositeNilradical :
    TemperedFaceOppositeNilradicalStatement (P₀ := P₀) (P := P) := by
    intro hAsym hR hmin h H hH hincl _ _ μG hμG π hirr hu htemp x μ hμ d S weight V L hlim X hX y
    let _ : μG.IsHaarMeasure := hμG
    have hcontra (Z : R.lieAlgebra) (α : ℝ) (hα : 0 < α) (hZ : ⁅P.splitLieMap H, Z⁆ = -α • Z) :
        L (harishChandraRealDerivative R π.toFrechet Z y) = 0 := by
      funext m
      let x' := harishChandraRealDerivative R π.toFrechet (R.adjoint (m : G) Z) x
      let y' := harishChandraRealDerivative R π.toFrechet Z y
      obtain ⟨E₀, _, _, _, hnonpos, hfaces⟩ := exists_temperedCoefficientExpansion
        hAsym hR P₀ hmin μG π hirr hu htemp x'.val y.val x'.property.1 y.property.1
      obtain ⟨E, hface, _, hreg⟩ := hfaces P h
      have hle (ν : P.ComplexDual) (hν : ν ∈ E.exponents) : (ν H).re ≤ 0 := by
        rw [hreg.1] at hν
        obtain ⟨ξ, hξ, rfl⟩ := hν
        exact hnonpos ξ hξ _ hincl
      have ht := contractingFaceRayCoefficient π hu x y H hH Z α hα hZ m E hface hle
      have hs := tendsto_normalizedFaceTranslateSample_zero
        (fun p => @inner ℂ π.Space _ x.val (π.action p y'.val)) (1, m, 1) H μ hμ d weight ht
      exact tendsto_nhds_unique ((hlim y' m).congr fun t =>
        normalizedFaceHarishChandraSample_apply π x.val H μ d weight t y' m) hs
    let D : R.lieAlgebra →ₗ[ℝ] V :=
      { toFun := fun Z => harishChandraRealDerivative R π.toFrechet Z y
        map_add' := fun Z W => by rw [map_add, LinearMap.add_apply]
        map_smul' := fun c Z => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    let K := ((L.restrictScalars ℝ).comp D).ker
    let i := R.lieAlgebra.toSubmodule.subtype
    have hsub : P.oppositeNilradical ≤ K.map i := by
      apply iSup_le
      intro α
      apply iSup_le
      intro hα W hW
      let Z : R.lieAlgebra := ⟨W, (P.mem_rootSpace.mp hW).1⟩
      have hneg : 0 < -α H := by
        simpa only [LinearMap.neg_apply] using
          hH (-α) ⟨P.isRoot_neg hα.1, by simpa only [LinearMap.neg_apply] using neg_pos.mpr hα.2⟩
      have hz : ⁅P.splitLieMap H, Z⁆ = -(-α H) • Z := by
        apply Subtype.ext
        change (H : 𝔸) * W - W * (H : 𝔸) = -(-α H) • W
        rw [neg_neg]
        exact (P.mem_rootSpace.mp hW).2 H
      exact ⟨Z, hcontra Z (-α H) hneg hz, rfl⟩
    obtain ⟨Z, hZ, heq⟩ := hsub hX
    have hZX : Z = X := Subtype.ext heq
    exact hZX ▸ hZ

end Langlands.RealReductive.CoefficientExpansion
