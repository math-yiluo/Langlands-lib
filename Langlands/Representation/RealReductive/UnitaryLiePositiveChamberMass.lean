import Langlands.Representation.RealReductive.UnitaryLieCompactRootPairing
import Langlands.Representation.RealReductive.UnitaryLiePositiveChamberPointMass
import Langlands.Representation.RealReductive.UnitaryVandermondeJets

/-!
# Trace-normalized mass in a positive angle chamber

The orthant profile of a scalar cutoff computes the mass of the
collision distribution in every chamber meeting the positive angle cone.
-/

open Filter Function Langlands.Analysis MeasureTheory Set
open scoped BigOperators Classical ComplexOrder ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "Pairs" i:max => Fin (min n (p i)) × Fin (n - min n (p i))
local notation "D" => collisionDerivative ι n (0 : Angles)
local notation "d" => unitaryLieCollisionDegree ι n
local notation "r" => unitaryLieBoostCrossCard n p

private local instance : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A

open private exists_cutoffTest from
  Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform
open private exists_scalarTest_one_on_image from
  Langlands.Representation.RealReductive.UnitaryLiePositiveChamberPointMass

/-- The collision coefficient on the sign-aligned cone for a Haar
measure with trace density one. -/
def unitaryLiePositiveChamberTraceMass (n : ℕ) (p : ι → ℕ) : ℂ :=
  (((-2 * Real.pi) ^ unitaryLieBoostCrossCard n p *
      unitaryLieCompactTraceMass (n := n) p : ℝ) : ℂ) *
    Complex.I ^ unitaryLieCollisionDegree ι n * unitaryLieCompactRootDerivative p
      (fun x : TorusAngles ι n => (unitaryLieCompactRootProduct p x : ℂ)) 0

/-- In a chamber meeting the positive angle cone, the mass is the
trace density scale times the compact mass and differential pairing,
with a factor of minus two pi for each cross root. -/
theorem unitaryLiePositiveChamberMass_eq_compactRootDerivative
    (μ : Measure G) [μ.IsHaarMeasure] {c : ℝ} (hc : 0 < c)
    (hμ : HasTraceDensity ι n μ (unitaryMatrices ι n p) (unitaryLie ι n p) c)
    (w : UnitaryWeylGroup ι n) {θ : Angles}
    (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p) :
    unitaryLiePositiveChamberMass μ w = (c : ℂ) * unitaryLiePositiveChamberTraceMass n p := by
  let L := unitaryLieConeTrace (n := n) p
  obtain ⟨φ, hφ0, _⟩ := exists_scalarTest_one_on_image L (0 : Tests)
  obtain ⟨F, hF⟩ := exists_cutoffTest φ L (unitaryLieConeTrace_mem_positiveDualCone p)
  have hcone0 : (0 : A) ∈ unitaryLiePositiveCone p := by
    intro i
    simpa [unitaryLieHermitianCoordinate] using
      (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef)
  have hF0 : F 0 = 1 := by simpa [hφ0] using hF hcone0
  obtain ⟨R, _, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hvanish (t : ℝ) (ht : R ≤ t) : φ t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact (not_lt_of_ge (ht.trans (le_abs_self t))) (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hR h)
  let P := unitaryOrthantProfile (Σ i, Pairs i) φ
  have hP : ContDiff ℝ ∞ P := contDiff_unitaryOrthantProfile _ φ.contDiff hvanish
  let K : ℂ := (↑(c * Real.pi ^ r * unitaryLieCompactTraceMass (n := n) p) : ℂ) *
    Complex.I ^ d
  let C (x : Angles) := (unitaryLieCompactRootProduct p x : ℂ)
  let S (x : Angles) := C x * P (L (torusAngleMap ι n x))
  have hS : ContDiff ℝ ∞ S := by
    refine (Complex.ofRealCLM.contDiff.comp
      (contDiff_unitaryLieCompactRootProduct (n := n) p)).mul ?_
    exact hP.comp (L.contDiff.comp (torusAngleMap ι n).toContinuousLinearMap.contDiff)
  have hweighted (x : Angles) (hx : x ∈ unitaryLiePositiveAngles p) :
      unitaryWeightedLieOrbital μ F x = K * S x :=
    unitaryWeightedLieOrbital_eq_compactRootProduct_profile p μ hc hμ hx φ.contDiff.continuous hF
  have hjet (x : Angles) (hx : x ∈ unitaryLiePositiveAngles p) :
      D (unitaryWeightedLieOrbital μ F) x = K * D S x := by
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ unitaryLiePositiveAngles p :=
      (isOpen_unitaryLiePositiveAngles p).mem_nhds hx
    have hnear : unitaryWeightedLieOrbital μ F =ᶠ[𝓝 x] fun y => K * S y := hmem.mono hweighted
    have he := (hnear.iteratedFDeriv ℝ (collisionRoots ι n (0 : Angles)).card).eq_of_nhds
    unfold collisionDerivative
    rw [he]
    have hm := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := K)
      (i := (collisionRoots ι n (0 : Angles)).card) (x := x)
      (hS.contDiffAt.of_le (by simp))
    let v (j : Fin d) := rootDirection ι n ((collisionRoots ι n (0 : Angles)).equivFin.symm j)
    exact congrArg (fun m => m v) hm
  let ray (t : ℝ) : Angles := t • θ
  have hcont : Continuous ray := continuous_id.smul continuous_const
  have hlim : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 (0 : Angles)) := by
    simpa [ray] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hchamber (t : ℝ) (ht : 0 < t) : ray t ∈ unitaryLieAngleChamber w := by
    intro i a b hab
    exact mul_lt_mul_of_pos_left (hw i hab) ht
  have hpositive (t : ℝ) (ht : 0 < t) : ray t ∈ unitaryLiePositiveAngles p := by
    intro q
    have hq := hθ q
    change 0 < if q.2.val < p q.1 then θ q else -θ q at hq
    change 0 < if q.2.val < p q.1 then t * θ q else -(t * θ q)
    by_cases h : q.2.val < p q.1 <;> simpa [h, mul_neg] using mul_pos ht hq
  have hray : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝[unitaryLieAngleChamber w] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_mem_nhdsWithin.mono hchamber⟩
  have hlimit := (tendsto_unitaryLiePositiveChamberMass μ w hw hθ F).comp hray
  rw [hF0, one_mul] at hlimit
  have hlimitS : Tendsto (fun t => K * D S (ray t)) (𝓝[>] (0 : ℝ)) (𝓝 (K * D S 0)) :=
    ((continuous_const.mul (continuous_collisionDerivative 0 hS)).tendsto 0).comp hlim
  have heq : (D (unitaryWeightedLieOrbital μ F) ∘ ray) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => K * D S (ray t) :=
    eventually_mem_nhdsWithin.mono fun t ht => hjet (ray t) (hpositive t ht)
  have hmass := tendsto_nhds_unique hlimit (hlimitS.congr' heq.symm)
  have hprofile : iteratedDeriv r P 0 = (-1 : ℂ) ^ r := by
    simpa only [P, unitaryLieBoostCrossCard, hφ0, Complex.real_smul, mul_one,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using
      iteratedDeriv_unitaryOrthantProfile (Σ i, Pairs i) φ.contDiff hvanish 0
  have hpow : (-(2 : ℂ) * (Real.pi : ℂ)) ^ r =
      (Real.pi : ℂ) ^ r * (2 : ℂ) ^ r * (-1 : ℂ) ^ r := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hpair := collisionDerivative_compactRootProduct_profile (n := n) p P hP
  change D S 0 = _ at hpair
  rw [hmass, hpair, hprofile]
  unfold K unitaryLiePositiveChamberTraceMass
  push_cast
  rw [hpow]
  ring

end

end Langlands.RealReductive
