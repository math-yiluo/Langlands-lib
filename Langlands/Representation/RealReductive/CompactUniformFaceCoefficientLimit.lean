import Langlands.Representation.RealReductive.CompactUniformLieDerivativeLimit
import Langlands.Representation.RealReductive.FaceRayLineSamplingDerivative
import Langlands.Representation.RealReductive.NormalizedFaceRightCoefficientDerivative

/-! # Smooth equivariant maps from compact-uniform face sampling -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- For a fixed left vector, normalized face sampling is linear in the
Harish-Chandra source vector. -/
def normalizedFaceHarishChandraSample (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ) {S : Finset ℝ} (weight : S → ℂ) (t : ℝ) :
    harishChandraSpace R π.toFrechet →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ) :=
  LinearMap.pi fun m => ∑ j : S,
    (Complex.exp (-μ H * (t : ℂ)) * weight j *
      (Complex.exp (↑(P.rho H * (t + j.val)) : ℂ) / (↑(t + j.val) : ℂ) ^ d)) •
        ((((innerSL ℂ x).comp (π.action ((P.splitPartExp ((t + j.val) • H) : G) * (m : G)))).toLinearMap).comp
          (harishChandraSpace R π.toFrechet).subtype)

theorem normalizedFaceHarishChandraSample_apply (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ) {S : Finset ℝ} (weight : S → ℂ) (t : ℝ)
    (y : harishChandraSpace R π.toFrechet) (m : P.zeroLeviSubgroup) :
    normalizedFaceHarishChandraSample π x H μ d weight t y m =
      normalizedFaceTranslateSample (fun p => ⟪x, π.action p y.val⟫_ℂ) (1, m, 1) H μ d weight t := by
  let c (j : S) :=
    Complex.exp (-μ H * (t : ℂ)) * weight j *
      (Complex.exp (↑(P.rho H * (t + j.val)) : ℂ) / (↑(t + j.val) : ℂ) ^ d)
  let B (j : S) : harishChandraSpace R π.toFrechet →ₗ[ℂ] ℂ :=
    (((innerSL ℂ x).comp (π.action ((P.splitPartExp ((t + j.val) • H) : G) * (m : G)))).toLinearMap).comp
      (harishChandraSpace R π.toFrechet).subtype
  change (∑ j, c j • B j) y = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, normalizedFaceTranslateSample,
    normalizedFaceValue, Subgroup.coe_one, one_mul, mul_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change c s * ⟪x, π.action ((P.splitPartExp ((t + s.val) • H) : G) * (m : G)) y.val⟫_ℂ = _
  dsimp only [c]
  ring

/-- Compact-uniform convergence for each source vector gives a linear limit map
into smooth functions on the zero Levi. The map intertwines the real Lie
derivatives and the right compact actions. -/
def CompactUniformFaceCoefficientLimitStatement : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := P.zeroLevi.expChartedSpace
  ∀ (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (H : P.splitPart) (μ : P.ComplexDual) (d : ℕ) (S : Finset ℝ) (weight : S → ℂ),
    let V := harishChandraSpace R π.toFrechet
    let A (t : ℝ) := normalizedFaceHarishChandraSample π x H μ d weight t
    (∀ y : V, ∃ f : P.zeroLeviSubgroup → ℂ, ∀ K : Set P.zeroLeviSubgroup, IsCompact K →
      TendstoUniformlyOn (fun t => A t y) f atTop K) →
    ∃ L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
      (∀ y (K : Set P.zeroLeviSubgroup), IsCompact K →
        TendstoUniformlyOn (fun t => A t y) (L y) atTop K) ∧
      (∀ y, ContMDiff 𝓘(ℝ, P.zeroLevi.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (L y)) ∧
      (∀ y (X : P.zeroLevi.lieAlgebra) (m : P.zeroLeviSubgroup),
        HasDerivAt (fun s : ℝ => L y (m * P.zeroLevi.exp (s • X)))
          (L (harishChandraRealDerivative R π.toFrechet (P.zeroLeviLieMap zeroLeviLieAlgebra X) y) m)
          0) ∧
      ∀ y (k : P.zeroLevi.maximalCompact) (m : P.zeroLeviSubgroup),
        L (harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y) m =
          L y (m * (k : P.zeroLeviSubgroup))

set_option maxHeartbeats 600000 in
theorem compactUniformFaceCoefficientLimit : CompactUniformFaceCoefficientLimitStatement (P := P) := by
  classical
  let _ := moduleNormedRing 𝔸
  let _ := moduleNormedAlgebra 𝔸
  let _ := P.zeroLevi.expChartedSpace
  intro π x H μ d S weight V A hlim
  choose F hF using hlim
  have hp (y : V) (m : P.zeroLeviSubgroup) :
      Tendsto (fun t => A t y m) atTop (𝓝 (F y m)) :=
    (hF y {m} isCompact_singleton).tendsto_at (by simp)
  let L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ) :=
    { toFun := F
      map_add' := fun y z => funext fun m =>
        tendsto_nhds_unique (hp (y + z) m) (((hp y m).add (hp z m)).congr fun t => by
          rw [map_add, Pi.add_apply])
      map_smul' := fun c y => funext fun m =>
        tendsto_nhds_unique (hp (c • y) m) (((hp y m).const_smul c).congr fun t => by
          rw [map_smul, Pi.smul_apply]) }
  let step (X : P.zeroLevi.lieAlgebra) (y : V) :=
    harishChandraRealDerivative R π.toFrechet (P.zeroLeviLieMap zeroLeviLieAlgebra X) y
  have hAc (t : ℝ) (y : V) : Continuous (A t y) := by
    change Continuous (fun m => A t y m)
    simp_rw [A, normalizedFaceHarishChandraSample_apply, normalizedFaceTranslateSample]
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro j _
    have hg : Continuous fun m : P.zeroLeviSubgroup =>
        (P.splitPartExp ((t + j.val) • H) : G) * (m : G) := continuous_const.mul continuous_subtype_val
    have hf : Continuous (fun m : P.zeroLeviSubgroup => ⟪x, π.action
        ((P.splitPartExp ((t + j.val) • H) : G) * (m : G)) y.val⟫_ℂ) :=
      continuous_const.inner (π.continuous_action.comp (hg.prodMk continuous_const))
    simp only [normalizedFaceValue, Subgroup.coe_one, one_mul, mul_one]
    exact (((hf.const_mul _).div_const _).const_mul (weight j))
  have hAd (t : ℝ) (y : V) (X : P.zeroLevi.lieAlgebra) (m : P.zeroLeviSubgroup) :
      HasDerivAt (fun s : ℝ => A t y (m * P.zeroLevi.exp (s • X))) (A t (step X y) m) 0 := by
    let f (z : V) (p : G) := ⟪x, π.action p z.val⟫_ℂ
    let a (s : ℝ) : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact :=
      (1, m * P.zeroLevi.exp (s • X), 1)
    have h (r : ℝ) : HasDerivAt (fun s => normalizedFaceValue (f y) (a s) H r)
        (normalizedFaceValue (f (step X y)) (a 0) H r) 0 := by
      simpa only [f, a, step, zero_smul, RealReductiveGroup.exp_zero, mul_one,
        inv_one, map_one, Module.End.one_apply] using
          (normalizedFaceRightCoefficientDerivative π x y 1 1 m X H r)
    simpa only [A, f, a, normalizedFaceHarishChandraSample_apply,
      zero_smul, RealReductiveGroup.exp_zero, mul_one] using
      (hasDerivAt_normalizedFaceTranslateSample (f y) (f (step X y)) a H μ d weight t 0 h)
  obtain ⟨hSmooth, hDeriv⟩ :=
    P.zeroLevi.compactUniformLieDerivativeLimit V (fun t y => A t y) F step hAc hAd hF
  refine ⟨L, hF, hSmooth, hDeriv, ?_⟩
  intro y k m
  let z := harishChandraKAction R π.toFrechet (P.zeroLeviCompactMap k) y
  have hcoef (p : G) : ⟪x, π.action p z.val⟫_ℂ =
      ⟪x, π.action (p * ((k : P.zeroLeviSubgroup) : G)) y.val⟫_ℂ := by
    rw [map_mul]
    rfl
  have hEq (t : ℝ) : A t z m = A t y (m * (k : P.zeroLeviSubgroup)) := by
    simp only [A, normalizedFaceHarishChandraSample_apply,
      normalizedFaceTranslateSample, normalizedFaceValue, Subgroup.coe_one, one_mul, mul_one,
      Subgroup.coe_mul, hcoef, mul_assoc]
  exact tendsto_nhds_unique (hp z m) ((hp y (m * (k : P.zeroLeviSubgroup))).congr
    fun t => (hEq t).symm)

end Langlands.RealReductive.CoefficientExpansion
