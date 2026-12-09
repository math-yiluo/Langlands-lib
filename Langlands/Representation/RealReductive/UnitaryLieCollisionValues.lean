import Langlands.Representation.RealReductive.UnitaryLieChamberJets
import Langlands.Representation.RealReductive.UnitaryCollisionMultiplierLimit

/-!
# Characteristic multipliers and the chamber collision value

For Haar measure and a smooth compactly supported ambient test, the full
collision derivative has a limit at the origin in each ordered chamber.
Nonleading characteristic coefficients annihilate this limit and detect
which supports can contribute to it.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Orderings" => UnitaryWeylGroup ι n
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "D" => collisionDerivative ι n (0 : Angles)

open private neg_I_smul_torusAngleMap from
  Langlands.Representation.RealReductive.UnitaryLieCharacteristicMultipliers

/-- The boundary jet evaluated on all positive root directions. -/
def unitaryLieChamberCollisionValue (μ : Measure G) (F : A → ℂ) (w : Orderings) : ℂ :=
  unitaryLieChamberJet μ F w (collisionRoots ι n (0 : Angles)).card 0
    (fun j => rootDirection ι n ((collisionRoots ι n (0 : Angles)).equivFin.symm j))

theorem tendsto_unitaryLieChamberCollisionValue (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : Orderings) :
    Tendsto (D (unitaryWeightedLieOrbital μ F)) (𝓝[unitaryLieAngleChamber w] 0)
      (𝓝 (unitaryLieChamberCollisionValue μ F w)) := by
  let k := (collisionRoots ι n (0 : Angles)).card
  let v (j : Fin k) := rootDirection ι n ((collisionRoots ι n (0 : Angles)).equivFin.symm j)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Angles) ℂ v
  exact (ev.continuous.tendsto _).comp
    (tendsto_unitaryLieChamberJet μ hF hS w k (zero_mem_closure_unitaryLieAngleChamber w))

private theorem boundedUnder_iteratedFDeriv_chamber (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : Orderings) (j : ℕ) :
    IsBoundedUnder (· ≤ ·) (𝓝[unitaryLieAngleChamber w] (0 : Angles))
      (fun x => ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) x‖) := by
  obtain ⟨B, _, hB⟩ :=
    exists_iteratedFDeriv_bound_unitaryWeightedLieOrbital μ hF hS zero_le_one j
  refine ⟨B, ?_⟩
  change ∀ᶠ θ in 𝓝[unitaryLieAngleChamber w] (0 : Angles),
    ‖iteratedFDeriv ℝ j (unitaryWeightedLieOrbital μ F) θ‖ ≤ B
  have hball : ∀ᶠ θ : Angles in 𝓝 0, θ ∈ Metric.closedBall (0 : Angles) 1 :=
    Metric.closedBall_mem_nhds _ zero_lt_one
  filter_upwards [eventually_mem_nhdsWithin, hball.filter_mono nhdsWithin_le_nhds] with θ hθ hb
  exact hB θ (unitaryLieAngleChamber_subset_regular w hθ) (by simpa using hb)

omit [Fintype ι] in
private theorem unitaryLieCharpolyCoeff_permute (i : ι) (k : ℕ) (u : Orderings)
    (θ : Angles) :
    unitaryLieCharpolyCoeff i k (torusAngleMap ι n (permuteUnitaryAngles u θ)) =
      unitaryLieCharpolyCoeff i k (torusAngleMap ι n θ) := by
  simp only [unitaryLieCharpolyCoeff, neg_I_smul_torusAngleMap, Matrix.charpoly_diagonal,
    permuteUnitaryAngles]
  exact congrArg (fun P => Polynomial.coeff P k)
    (Equiv.prod_comp (u i) fun j => Polynomial.X - Polynomial.C (θ (i, j) : ℂ))

omit [Fintype ι] in
private theorem unitaryLieCharpolyCoeff_zero (i : ι) (k : Fin n) :
    unitaryLieCharpolyCoeff i k (0 : A) = 0 := by
  simp [unitaryLieCharpolyCoeff, Matrix.charpoly_zero, Polynomial.coeff_X_pow, k.isLt.ne]

/-- A nonleading characteristic coefficient annihilates the chamber collision value. -/
theorem unitaryLieChamberCollisionValue_charpolyMultiplierTest
    (μ : Measure G) [IsHaarMeasure μ] (w : Orderings) (i : ι) (k : Fin n) (F : Tests) :
    unitaryLieChamberCollisionValue μ (unitaryLieCharpolyMultiplierTest i k F).toFun w = 0 := by
  let a (θ : Angles) := unitaryLieCharpolyCoeff i k (torusAngleMap ι n θ)
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_unitaryLieCharpolyCoeff i k).comp (torusAngleMap ι n).toContinuousLinearMap.contDiff
  have ha0 : a 0 = 0 := by
    change unitaryLieCharpolyCoeff i k (torusAngleMap ι n 0) = 0
    rw [map_zero, unitaryLieCharpolyCoeff_zero i k]
  have hprod := tendsto_collisionDerivative_mul_invariant
    (f := unitaryWeightedLieOrbital μ F.toFun) nhdsWithin_le_nhds ha
    (unitaryLieCharpolyCoeff_permute i k)
    (eventually_mem_nhdsWithin.mono fun θ hθ =>
      contDiffAt_unitaryWeightedLieOrbital μ F.contDiff F.hasCompactSupport
        (unitaryLieAngleChamber_subset_regular w hθ))
    (fun j _ => boundedUnder_iteratedFDeriv_chamber μ F.contDiff F.hasCompactSupport w j)
    (tendsto_unitaryLieChamberCollisionValue μ F.contDiff F.hasCompactSupport w)
  let H := unitaryLieCharpolyMultiplierTest i k F
  have he : unitaryWeightedLieOrbital μ H.toFun =
      fun θ => a θ * unitaryWeightedLieOrbital μ F.toFun θ :=
    funext (unitaryWeightedLieOrbital_charpolyMultiplierTest μ i k F)
  have hzero : Tendsto (D (unitaryWeightedLieOrbital μ H.toFun))
      (𝓝[unitaryLieAngleChamber w] 0) (𝓝 0) := by
    rw [he]
    simpa only [ha0, zero_mul] using hprod
  have : NeBot (𝓝[unitaryLieAngleChamber w] (0 : Angles)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_unitaryLieAngleChamber w)
  exact tendsto_nhds_unique
    (tendsto_unitaryLieChamberCollisionValue μ H.contDiff H.hasCompactSupport w) hzero

/-- When the compact support misses the joint zero set of the nonleading
characteristic coefficients, the weighted orbital integral vanishes near zero. -/
theorem unitaryWeightedLieOrbital_eventuallyEq_zero_of_support (μ : Measure G)
    {F : A → ℂ} (hS : HasCompactSupport F)
    (hmiss : ∀ X ∈ tsupport F, ∃ (i : ι) (k : Fin n), unitaryLieCharpolyCoeff i k X ≠ 0) :
    unitaryWeightedLieOrbital μ F =ᶠ[𝓝 (0 : Angles)] 0 := by
  let c (X : A) (q : ι × Fin n) := unitaryLieCharpolyCoeff q.1 q.2 X
  have hc : Continuous c := continuous_pi fun q =>
    (contDiff_unitaryLieCharpolyCoeff q.1 q.2).continuous
  have ho : IsOpen (c '' tsupport F)ᶜ := (hS.image hc).isClosed.isOpen_compl
  have hz : c (torusAngleMap ι n 0) = 0 := by
    rw [map_zero]
    ext q
    exact unitaryLieCharpolyCoeff_zero q.1 q.2
  have hn : c (torusAngleMap ι n 0) ∈ (c '' tsupport F)ᶜ := by
    rintro ⟨X, hX, he⟩
    obtain ⟨i, k, hk⟩ := hmiss X hX
    exact hk (congrFun (he.trans hz) (i, k))
  have hnear := (ho.preimage (hc.comp (torusAngleMap ι n).toContinuousLinearMap.continuous)).mem_nhds hn
  filter_upwards [hnear] with θ hθ
  have hF (g : G) : F (unitaryLieMatrixConjugation g (torusAngleMap ι n θ)) = 0 := by
    by_contra hf
    apply hθ
    exact ⟨_, subset_tsupport _ hf, funext fun q => unitaryLieCharpolyCoeff_conj q.1 q.2 g _⟩
  simp only [unitaryWeightedLieOrbital, ← unitaryLieMatrixOrbitGroupIntegral_torusAngleMap,
    unitaryLieMatrixOrbitGroupIntegral, hF, integral_zero, mul_zero, Pi.zero_apply]

/-- The collision value is supported on the nilpotent locus, expressed by
vanishing of the nonleading characteristic coefficients. -/
theorem unitaryLieChamberCollisionValue_eq_zero_of_support (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) (w : Orderings)
    (hmiss : ∀ X ∈ tsupport F, ∃ (i : ι) (k : Fin n), unitaryLieCharpolyCoeff i k X ≠ 0) :
    unitaryLieChamberCollisionValue μ F w = 0 := by
  have hnear := (unitaryWeightedLieOrbital_eventuallyEq_zero_of_support μ hS hmiss).iteratedFDeriv
    ℝ (collisionRoots ι n (0 : Angles)).card
  have he : D (unitaryWeightedLieOrbital μ F) =ᶠ[𝓝[unitaryLieAngleChamber w] 0] 0 := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with θ hθ
    simp [collisionDerivative, hθ]
  have : NeBot (𝓝[unitaryLieAngleChamber w] (0 : Angles)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_unitaryLieAngleChamber w)
  exact tendsto_nhds_unique (tendsto_unitaryLieChamberCollisionValue μ hF hS w)
    (tendsto_const_nhds.congr' he.symm)

end

end Langlands.RealReductive
