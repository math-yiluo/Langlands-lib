import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.LanglandsClassification.InducedCoefficientMajorant
import Langlands.Representation.RealReductive.LanglandsClassification.IwasawaParameterDominance
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.LanglandsClassification.StandardParabolicClosedChamber
import Langlands.Representation.RealReductive.SphericalXiChamberPolynomialBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Closed-chamber growth of normalized induced coefficients -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Archimedean Langlands.LinearLieGroup
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem exists_parameterWeight_right_bound (d : R.IwasawaCoordinates) (a : 𝔸) (g : G) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : G, d.parameterWeight a (z * g) ≤ B * d.parameterWeight a z := by
  let f (k : R.maximalCompact) := d.parameterWeight a ((k : G) * g)
  have hf : Continuous f :=
    (d.continuous_parameterWeight a).comp (continuous_subtype_val.mul continuous_const)
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
  obtain ⟨j, -, hj⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  let L := d.rho + (traceFormLinearRight a).comp
    (R.lieAlgebra.subtype.comp d.split.toSubmodule.subtype)
  refine ⟨f j, Real.exp_pos _, fun z => ?_⟩
  obtain ⟨X, Y, k, hk⟩ := d.exists_iwasawa_factors z
  have hproj : d.projection (z * g) = d.projection z + d.projection ((k : G) * g) := by
    rw [hk, d.projection_factors, mul_assoc, mul_assoc, d.projection_exp_split_mul,
      d.projection_exp_nilpotent_mul]
  change Real.exp (L (d.projection (z * g))) ≤ f j * Real.exp (L (d.projection z))
  rw [hproj, map_add, Real.exp_add, mul_comm (Real.exp (L (d.projection z)))]
  exact mul_le_mul_of_nonneg_right (hj (Set.mem_univ k)) (Real.exp_pos _).le

private theorem exists_parameterWeight_integral_le (P : ParabolicPair R)
    (hR : R.IsInnerType) (hmin : P.IsMinimal) (A H : P.splitPart)
    (hA : ∀ α ∈ P.positiveRoots, 0 ≤ α A) (hH : ∀ α ∈ P.positiveRoots, 0 ≤ α H) (g : G) :
    let d := P.minimalIwasawaCoordinates hmin
    let X := P.minimalIwasawaSplitEquiv hmin H
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t →
      (∫ k : R.maximalCompact,
        d.parameterWeight (A : 𝔸) ((k : G) * (R.exp (t • (X : R.lieAlgebra)) * g))
          ∂R.maximalCompactHaar) ≤
        B * Real.exp (t * traceForm (A : 𝔸) (H : 𝔸)) *
          R.sphericalXi d (R.exp (t • (X : R.lieAlgebra))) := by
  intro d X
  obtain ⟨B, hB, hshift⟩ := exists_parameterWeight_right_bound d (A : 𝔸) g
  refine ⟨B, hB, fun t ht => ?_⟩
  let e := R.exp (t • (X : R.lieAlgebra))
  let b := traceForm (A : 𝔸) (H : 𝔸)
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
  rw [RealReductiveGroup.sphericalXi_eq_integral_iwasawaWeight, ← integral_const_mul]
  change (∫ k : R.maximalCompact, d.parameterWeight (A : 𝔸) ((k : G) * (e * g))
    ∂R.maximalCompactHaar) ≤ ∫ k : R.maximalCompact,
    (B * Real.exp (t * b)) * d.iwasawaWeight ((k : G) * e) ∂R.maximalCompactHaar
  apply integral_mono
  · exact ((d.continuous_parameterWeight (A : 𝔸)).comp
      (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (d.continuous_iwasawaWeight.comp
      (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro k
    change d.parameterWeight (A : 𝔸) ((k : G) * (e * g)) ≤
      B * Real.exp (t * b) * d.iwasawaWeight ((k : G) * e)
    rw [← mul_assoc (k : G) e g]
    refine (hshift ((k : G) * e)).trans ?_
    simp only [RealReductiveGroup.IwasawaCoordinates.parameterWeight,
      RealReductiveGroup.IwasawaCoordinates.iwasawaWeight, Real.exp_add]
    rw [mul_comm (Real.exp (d.rho (d.projection ((k : G) * e)))), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (P.traceForm_projection_le_of_closed hR hmin A H hA hH k t ht)) hB.le)
      (Real.exp_nonneg _)

private theorem cartanLength_exp_smul_of_nonneg (Z : R.pSpace) {t : ℝ} (ht : 0 ≤ t) :
    R.cartanLength (R.exp (t • (Z : R.lieAlgebra))) =
      t * R.cartanLength (R.exp (Z : R.lieAlgebra)) := by
  change R.cartanLength (R.exp ((t • Z : R.pSpace) : R.lieAlgebra)) = _
  rw [R.cartanLength_exp_eq_sqrt_traceForm, R.cartanLength_exp_eq_sqrt_traceForm]
  simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show t * (t * involutionTraceForm R.dagger (Z : R.lieAlgebra) (Z : R.lieAlgebra)) / 2 =
    (t * t) * (involutionTraceForm R.dagger (Z : R.lieAlgebra) (Z : R.lieAlgebra) / 2) by ring,
    Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]

private theorem eventually_polynomial_mul_exp_le (L : ℝ) (hL : 0 ≤ L) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, (1 + t * L) ^ n * Real.exp (-ε * t) ≤ (1 + L) ^ n := by
  have hlim : Tendsto (fun t : ℝ => t ^ n * Real.exp (-ε * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const zero_lt_one] with t ht he
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hbase : 1 + t * L ≤ (1 + L) * t := by linarith
  calc
    _ ≤ ((1 + L) * t) ^ n * Real.exp (-ε * t) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (Real.exp_nonneg _)
    _ = (1 + L) ^ n * (t ^ n * Real.exp (-ε * t)) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he.le (show 0 ≤ (1 + L) ^ n by positivity)

/-- Every compact-finite normalized induced coefficient satisfies the
closed-chamber upper rate with a fixed right translate. -/
theorem inducedClosedChamberGrowth : InducedClosedChamberGrowthStatement.{u, v, w} R := by
  intro hR P₀ hmin P σ ν hStd hData a ha π x y g H hH ε hε
  let d := P₀.minimalIwasawaCoordinates hmin
  let X := P₀.minimalIwasawaSplitEquiv hmin H
  let A : P₀.splitPart := ⟨a, hStd.1 a.property⟩
  have haOpen (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) : 0 < α a := by
    obtain ⟨U, hU⟩ := P.exists_isTraceDual_of_linearForm α
    have hp := hData.2 α hα U hU
    rw [← ha U, traceForm_comm (a : 𝔸) (U : 𝔸), hU a] at hp
    exact hp
  have hA : ∀ α ∈ P₀.positiveRoots, 0 ≤ α A :=
    (standardParabolicClosedChamber P P₀ hStd a haOpen).1
  obtain ⟨C, hC, hCoeff⟩ := P.inducedCoefficient_majorant σ ν hmin hStd hR hData.1 a ha x y
  obtain ⟨B, hB, hIntegral⟩ := exists_parameterWeight_integral_le P₀ hR hmin A H hA hH g
  obtain ⟨m, basis, α, hα, hroot, -⟩ := d.positiveRootBasis
  have hX (i : Fin m) : 0 ≤ α i X :=
    hH _ (P₀.minimalIwasawa_root_of_eigenvector hmin (hα i)
      (fun h => basis.ne_zero i (Subtype.ext h)) (hroot i))
  obtain ⟨D, n, hD, hXi⟩ := d.sphericalXiChamberPolynomialBound basis α hα hroot
  let Z : R.pSpace := ⟨(X : R.lieAlgebra), d.isMaximalAbelian.prop.1 X.property⟩
  let L := R.cartanLength (R.exp (Z : R.lieAlgebra))
  let b := traceForm (a : 𝔸) (H : 𝔸)
  let r := P₀.rho H
  refine ⟨C * B * D * (1 + L) ^ n, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_polynomial_mul_exp_le L (R.cartanLength_nonneg _) n hε] with t ht hPoly
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  let e := R.exp (t • (X : R.lieAlgebra))
  have he : (P₀.splitPartExp (t • H) : G) = e := by
    rw [P₀.coe_splitPartExp]
    rfl
  have hρ : d.rho (t • X) = t * r := by
    rw [map_smul, smul_eq_mul, P₀.minimalIwasawa_rho]
  have hlength : R.cartanLength e = t * L := cartanLength_exp_smul_of_nonneg Z ht₀
  have hXi' := hXi (t • X) (fun i => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht₀ (hX i))
  change R.sphericalXi d e ≤ D * Real.exp (-d.rho (t • X)) * (1 + R.cartanLength e) ^ n at hXi'
  rw [hρ, hlength] at hXi'
  rw [he, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero]
  let c (z : G) : ℂ := @inner ℂ π.Space _ y.val (π.action z x.val)
  change Real.exp (-t * (b - r + ε)) * ‖c (e * g)‖ ≤ _
  have hc : ‖c (e * g)‖ ≤ C * (B * Real.exp (t * b) * R.sphericalXi d e) :=
    (hCoeff (e * g)).trans (mul_le_mul_of_nonneg_left (hIntegral t ht₀) hC)
  calc
    _ ≤ Real.exp (-t * (b - r + ε)) * (C * (B * Real.exp (t * b) * R.sphericalXi d e)) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
    _ ≤ Real.exp (-t * (b - r + ε)) *
        (C * (B * Real.exp (t * b) * (D * Real.exp (-(t * r)) * (1 + t * L) ^ n))) := by
      gcongr
    _ = C * B * D * ((1 + t * L) ^ n * Real.exp (-ε * t)) := by
      have hExps : Real.exp (-t * (b - r + ε)) * Real.exp (t * b) * Real.exp (-(t * r)) =
          Real.exp (-ε * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [← hExps]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPoly (mul_nonneg (mul_nonneg hC hB.le) hD.le)

end Langlands.RealReductive
