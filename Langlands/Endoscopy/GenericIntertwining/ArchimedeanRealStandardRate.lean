import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLAnalytic
import Langlands.Representation.Archimedean.RealLanglandsDominanceCore

/-! # Testing real GL standard module exponents by tempered decay -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open Langlands.LocalFactor.Archimedean MeasureTheory Filter
open RealLeviDuality RealPrincipalSeriesDuality PartialJacquet JacquetDual JacquetKernel
  MatrixCoefficientAnalytic RealStrictCharacterLanglandsQuotient RealReverseTransfer
  RealLanglandsDominance
open scoped Matrix.Norms.Operator TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] measurableSpaceK
private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

universe w
variable {n : ℕ} {ds : List RealBlock}

/-- Standard module coefficient with the translation on the dual vector. -/
def realStandardCoefficient (z : DualSpace n ds) (v : StdSpace n ds) (g : GeneralLinear n ℝ) : ℂ :=
  ∫ k, z.val ((k : GeneralLinear n ℝ) * g) * v.val k ∂haarK n

theorem realStandardCoefficient_one (z : DualSpace n ds) (v : StdSpace n ds) :
    realStandardCoefficient z v 1 = pairDual ds z v := by
  simp only [realStandardCoefficient, pairDual_apply, mul_one]

theorem diagonalRay_real (d : Fin n → ℝ) (t : ℝ) :
    diagonalRay ℝ d t = expDiagonal d t := by
  apply Units.ext
  rw [diagonalRay_val, expDiagonal_val]
  simp

private theorem realStandardCoefficient_neg (z : DualSpace n ds) (v : StdSpace n ds)
    (d : Fin n → ℝ) (t : ℝ) :
    realStandardCoefficient z v (diagonalRay ℝ d (-t)) =
      MatrixCoefficientAnalytic.matrixCoefficient ((haarK n).map (toUnitaryGroup n)) v.val
        (z.val ∘ Unitary.toUnits)
        (expDiagonal d t) := by
  rw [realStandardCoefficient, ← integral_mul_inv_swap (isSignedPower ds) z.2.1
    (realStandardModule_le_principalSeries n ds v.2.1), diagonalRay_neg, inv_inv,
    diagonalRay_real]
  exact (integral_map_toUnitaryGroup
    (f := fun y => v.val (y * expDiagonal d t) * z.val y)
    (((continuous_of_mem_kFiniteFunctions v.2).comp (continuous_id.mul continuous_const)).mul
      (continuous_of_mem z.2))).symm

theorem realStandardCoefficient_analytic (z : DualSpace n ds) (d : Fin n → ℝ) :
    IsAnalyticCoefficientFamily (realStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] realDiagonal ℝ n d))
      (fun v t => realStandardCoefficient z v (diagonalRay ℝ d (-t))) := by
  intro v t
  have he : realDiagonal ℝ n d = Matrix.diagonal d := by simp [realDiagonal]
  simp only [realStandardCoefficient_neg, he, realStandardLie_one_tmul_apply_coe]
  simpa only [one_mul] using analyticAt_matrixCoefficient ((haarK n).map (toUnitaryGroup n))
    _ (isSignedPower ds).eq
    (mem_kFiniteFunctions_principalSeries v.2)
    ((continuous_of_mem z.2).comp continuous_unitary_toUnits) 1 d t

theorem realStandardCoefficient_rate
    [MeasurableSpace (glReal n).zeroGroup] [BorelSpace (glReal n).zeroGroup]
    (μ : Measure (glReal n).zeroGroup) [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ)}
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glReal n) π μ)
    {b : Block ℝ n} (T : BlockEmbedding π b) (hb : b.IsIrreducibleAdmissible)
    {p : StdSpace n ds →ₗ[ℂ] b.KFinite} (hp0 : p ≠ 0)
    (hp : IsRealStandardIntertwiner n b.gkRep b.gkLie ds p)
    (z : DualSpace n ds) (hz : ∀ v ∈ LinearMap.ker p, pairDual ds z v = 0)
    (v : StdSpace n ds) {d : Fin n → ℝ} {s : ℝ}
    (hl : HasExponentialLowerBound (fun t => realStandardCoefficient z v (diagonalRay ℝ d t)) s) :
    s ≤ -diagonalRho d := by
  have hZ := isFiniteVector_dual_of_equivariant (pairDual ds) (pairDual_equivariant ds)
    ((isRealGKModule_principalSeries n (dualChar (realPositionCharacter ds))).1 z)
  have hR := connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)
  have h0 (u : StdSpace n ds) :
      realStandardCoefficient z u (diagonalRay ℝ d (-0)) = pairDual ds z u := by
    rw [neg_zero, diagonalRay, generalLinearRealExp_zero, realStandardCoefficient_one]
  have h := T.tempered_quotient_rate (glReal n) rfl (fun _ => rfl) hR (glReal_maximalCompact n)
    hi hu hb.2 (realStandardRep n ds) p hp.map_realStandardRep (hp.surjective hb.1 hp0)
    (d := d) (hp.map_realStandardLie _) hZ hz (realStandardCoefficient_analytic z d)
    h0 μ ht v (s := s) (by simpa only [neg_neg] using hl)
  simpa using h

open RealInducedStandardBound RealLeviChart RealLeviSlices RealTieClasses GramFormula

section Classes
variable {c : ℕ}

theorem scaleGL_eq_diagonalRay (sz : Fin c → ℕ) {s : ℝ} (hs : 0 < s) :
    scaleGL sz hs = diagonalRay ℝ (fun p => (cls sz p : ℝ)) (Real.log s) := by
  rw [diagonalRay_real]
  apply Units.ext
  rw [scaleGL_val, expDiagonal_val]
  congr 1
  funext p
  rw [scaleVec, ← Real.rpow_natCast, Real.rpow_def_of_pos hs]

theorem scaleExponent_eq_sub (sz : Fin c → ℕ) (t : ℕ → ℝ) :
    scaleExponent sz t = -diagonalRho (fun p => (cls sz p : ℝ)) -
      ∑ p : Fin (∑ i, sz i), (cls sz p : ℝ) * t p := by
  rw [scaleExponent, diagonalRho, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- A tempered quotient forces a nonnegative sum of position exponents
weighted by the increasing indices of their tie classes. -/
theorem real_tempered_weighted_nonneg {dss : Fin c → List RealBlock}
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x)
    [MeasurableSpace (glReal (∑ i, RealLeviSlices.sz dss i)).zeroGroup]
    [BorelSpace (glReal (∑ i, RealLeviSlices.sz dss i)).zeroGroup]
    (μ : Measure (glReal (∑ i, RealLeviSlices.sz dss i)).zeroGroup) [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{0,w} (GeneralLinear (∑ i, RealLeviSlices.sz dss i) ℝ)}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (glReal (∑ i, RealLeviSlices.sz dss i)) π μ)
    {b : Block ℝ (∑ i, RealLeviSlices.sz dss i)} (T : BlockEmbedding π b)
    (hb : b.IsIrreducibleAdmissible)
    {p : StdSpace (∑ i, RealLeviSlices.sz dss i) (flat dss) →ₗ[ℂ] b.KFinite}
    (hp0 : p ≠ 0)
    (hp : IsRealStandardIntertwiner _ b.gkRep b.gkLie (flat dss) p) :
    0 ≤ ∑ q : Fin (∑ i, RealLeviSlices.sz dss i), (cls (RealLeviSlices.sz dss) q : ℝ) *
      realPositionBlockExponent (flat dss) q := by
  have hanti := anti_of_tieClasses heq hlt
  have hstrict := strict_of_tieClasses hlt
  have hX := irreducible_cl realTemperedStandardIrreducible heq
  obtain ⟨φ, hφ, h0, hh0, hθ⟩ := realLeviWitness realLeviChartIntegrable c dss hanti hstrict hX
  have hK := hp.isGKSubmodule_ker
  have hne : LinearMap.ker p ≠ ⊤ := fun h => hp0 (LinearMap.ker_eq_top.mp h)
  obtain ⟨z, hz, hzann, hprod⟩ :=
    realLeviDensity c dss hX φ hφ (LinearMap.ker p) hK.1 hK.2 hne
  have hθz : RealLeviPairing.theta (slots (flat dss) (∑ i, RealLeviSlices.sz dss i)) z h0 ≠ 0 :=
    fun h => hθ z hz hprod h
  obtain ⟨ε, hε, hlow⟩ := exists_lower realLeviChartIntegrable realLeviParabolicIntegration
    (realRank_flat dss) hanti hstrict hz hh0 hθz
  let d := fun q => (cls (RealLeviSlices.sz dss) q : ℝ)
  let s := scaleExponent (RealLeviSlices.sz dss) (realPositionBlockExponent (flat dss))
  have hl : HasExponentialLowerBound (fun t => realStandardCoefficient
      (ds := flat dss) ⟨z, hz⟩ ⟨h0, hh0⟩ (diagonalRay ℝ d t)) s := by
    have hm : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    refine ⟨fun m => Real.log ((m : ℝ) + 1), Real.tendsto_log_atTop.comp hm, ε, hε, ?_⟩
    filter_upwards [hlow] with m hm
    rw [norm_scaleChar (isSignedPower (flat dss)) (cast_add_one_pos m), scaleExponent_re_flat,
      Real.rpow_def_of_pos (cast_add_one_pos m), scaleGL_eq_diagonalRay, mul_comm (Real.log _)] at hm
    exact hm
  have h := realStandardCoefficient_rate μ hi hu ht T hb hp0 hp ⟨z, hz⟩
    (fun x hx => hzann x hx) ⟨h0, hh0⟩ hl
  unfold s d at h
  rw [scaleExponent_eq_sub] at h
  linarith only [h]

end Classes

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
