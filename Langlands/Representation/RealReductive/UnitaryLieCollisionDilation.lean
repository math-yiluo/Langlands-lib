import Langlands.Representation.RealReductive.UnitaryLieCollisionValues

/-!
# Positive dilations of the chamber collision value

The linear Vandermonde is homogeneous of degree equal to the number of
positive roots. In the full collision derivative the change of variables
contributes the same power of a positive dilation, so the two factors cancel.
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
local notation "R" => collisionRoots ι n (0 : Angles)
local notation "D" => collisionDerivative ι n (0 : Angles)

/-- The degree of the linear Vandermonde, or the number of positive roots
at the zero angle. -/
def unitaryLieCollisionDegree (ι : Type*) [Fintype ι] (n : ℕ) : ℕ :=
  (collisionRoots ι n (0 : TorusAngles ι n)).card

/-- Every positive-root gap contributes one power of the dilation. -/
theorem unitaryLieVandermonde_smul (s : ℝ) (θ : Angles) :
    unitaryLieVandermonde (s • θ) = s ^ unitaryLieCollisionDegree ι n • unitaryLieVandermonde θ := by
  let gap (x : Angles) (r : ι × Fin n × Fin n) : ℂ :=
    ((x (r.1, r.2.1) - x (r.1, r.2.2) : ℝ) : ℂ) * Complex.I
  have hprod (x : Angles) : unitaryLieVandermonde x = ∏ r ∈ R, gap x r := by
    simp only [unitaryLieVandermonde, collisionRoots, Pi.zero_apply, and_true,
      Finset.prod_filter, Fintype.prod_prod_type, gap]
  rw [hprod, hprod, unitaryLieCollisionDegree, Finset.smul_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp [gap, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc]

private theorem unitaryWeightedLieOrbital_smul_angle (μ : Measure G) (F : A → ℂ)
    (s : ℝ) (θ : Angles) :
    unitaryWeightedLieOrbital μ F (s • θ) =
      s ^ unitaryLieCollisionDegree ι n •
        unitaryWeightedLieOrbital μ (fun X => F (s • X)) θ := by
  simp only [unitaryWeightedLieOrbital, unitaryLieVandermonde_smul,
    ← unitaryLieMatrixOrbitGroupIntegral_torusAngleMap, unitaryLieMatrixOrbitGroupIntegral,
    map_smul, smul_mul_assoc]

private theorem collisionDerivative_unitaryWeightedLieOrbital_smul
    (μ : Measure G) [IsHaarMeasure μ] {F : A → ℂ} {s : ℝ} (hs : s ≠ 0)
    (hF : ContDiff ℝ ∞ (fun X => F (s • X)))
    (hS : HasCompactSupport (fun X => F (s • X))) {θ : Angles}
    (hθ : θ ∈ unitaryLieRegularAngles) :
    D (unitaryWeightedLieOrbital μ (fun X => F (s • X))) θ =
      D (unitaryWeightedLieOrbital μ F) (s • θ) := by
  let e : Angles ≃L[ℝ] Angles :=
    (LinearEquiv.smulOfNeZero ℝ Angles s hs).toContinuousLinearEquiv
  let Φ := unitaryWeightedLieOrbital μ F
  let Ψ := unitaryWeightedLieOrbital μ (fun X => F (s • X))
  let m := unitaryLieCollisionDegree ι n
  let v (j : Fin m) := rootDirection ι n ((R).equivFin.symm j)
  have hscale : Φ ∘ e = fun x => s ^ m • Ψ x := by
    exact funext (unitaryWeightedLieOrbital_smul_angle μ F s)
  have hΨ : ContDiffAt ℝ (m : ℕ∞ω) Ψ θ :=
    (contDiffAt_unitaryWeightedLieOrbital μ hF hS hθ).of_le (by simp)
  have hchain := e.iteratedFDerivWithin_comp_right Φ uniqueDiffOn_univ
    (x := θ) (mem_univ _) m
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hchain
  change iteratedFDeriv ℝ m Ψ θ v = iteratedFDeriv ℝ m Φ (s • θ) v
  apply smul_right_injective ℂ (pow_ne_zero m hs)
  calc
    s ^ m • iteratedFDeriv ℝ m Ψ θ v =
        iteratedFDeriv ℝ m (Φ ∘ e) θ v := by
      rw [hscale, iteratedFDeriv_const_smul_apply' hΨ]
      rfl
    _ = s ^ m • iteratedFDeriv ℝ m Φ (s • θ) v := by
      rw [hchain]
      change iteratedFDeriv ℝ m Φ (s • θ) (fun j => s • v j) = _
      rw [ContinuousMultilinearMap.map_smul_univ]
      simp

/-- The collision value in an ordered chamber is invariant under precomposing
the smooth compactly supported test with a positive dilation. -/
theorem unitaryLieChamberCollisionValue_smul (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F)
    {s : ℝ} (hs : 0 < s) (w : Orderings) :
    unitaryLieChamberCollisionValue μ (fun X => F (s • X)) w =
      unitaryLieChamberCollisionValue μ F w := by
  let e : A ≃L[ℝ] A :=
    (LinearEquiv.smulOfNeZero ℝ A s hs.ne').toContinuousLinearEquiv
  have hFe : ContDiff ℝ ∞ (fun X => F (s • X)) :=
    hF.comp e.toContinuousLinearMap.contDiff
  have hSe : HasCompactSupport (fun X => F (s • X)) :=
    hS.comp_homeomorph e.toHomeomorph
  let C := unitaryLieAngleChamber w
  have ht : Tendsto (fun θ : Angles => s • θ) (𝓝[C] 0) (𝓝[C] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono ?_⟩
    · have hzero : Tendsto (fun θ : Angles => s • θ) (𝓝 0) (𝓝 (s • 0 : Angles)) :=
        (continuous_id.const_smul s).tendsto 0
      rw [smul_zero] at hzero
      exact hzero.mono_left nhdsWithin_le_nhds
    · intro θ hθ i a b hab
      exact mul_lt_mul_of_pos_left (hθ i hab) hs
  have hlim := (tendsto_unitaryLieChamberCollisionValue μ hF hS w).comp ht
  have : (𝓝[C] (0 : Angles)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_unitaryLieAngleChamber w)
  exact tendsto_nhds_unique (tendsto_unitaryLieChamberCollisionValue μ hFe hSe w)
    (hlim.congr' (eventually_mem_nhdsWithin.mono fun θ hθ =>
      (collisionDerivative_unitaryWeightedLieOrbital_smul μ hs.ne' hFe hSe
        (unitaryLieAngleChamber_subset_regular w hθ)).symm))

end

end Langlands.RealReductive
