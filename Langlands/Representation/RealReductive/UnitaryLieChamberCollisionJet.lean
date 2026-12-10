import Langlands.Representation.RealReductive.UnitaryLieCollisionValues
import Langlands.Representation.RealReductive.UnitaryLieWallJetReflection

/-! # Evaluation of the full collision derivative on chamber closures -/

open Filter Function MeasureTheory Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Orderings" => UnitaryWeylGroup ι n
local notation "roots" => collisionRoots ι n (0 : Angles)
local notation "directions" => (fun j => rootDirection ι n (Equiv.symm (Finset.equivFin roots) j))

/-- Evaluate the jet at `x` on the full tuple of positive root directions. -/
def unitaryLieChamberCollisionJet (μ : Measure G) (F : A → ℂ) (w : Orderings) (x : Angles) : ℂ :=
  unitaryLieChamberDirectionalJet μ F w directions x

theorem continuousWithinAt_unitaryLieChamberCollisionJet
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) (w : Orderings) {x : Angles}
    (hx : x ∈ closure (unitaryLieAngleChamber w)) :
    ContinuousWithinAt (unitaryLieChamberCollisionJet μ F w)
      (closure (unitaryLieAngleChamber w)) x :=
  (hasFDerivWithinAt_unitaryLieChamberDirectionalJet μ hF hS w directions hx).continuousWithinAt

private theorem unitaryCollisionOrientation_wallSwap_zero (i : ι) {k l : Fin n} (hkl : k < l) :
    unitaryCollisionOrientation (unitaryLieWallSwap i k l) (0 : Angles) = -1 := by
  have h := collisionDerivative_vandermonde_permute (unitaryLieWallSwap i k l) (0 : Angles) 0
  let d := collisionDerivative ι n (0 : Angles) (vandermonde ι n) 0
  change (unitaryCollisionOrientation (unitaryLieWallSwap i k l) (0 : Angles) : ℂ) * d =
    unitaryWeylSign (unitaryLieWallSwap i k l) * d at h
  rw [unitaryWeylSign_unitaryLieWallSwap i hkl] at h
  exact_mod_cast mul_right_cancel₀ (collisionDerivative_vandermonde_ne_zero (0 : Angles)) h

private theorem iteratedFDeriv_unitaryWeightedLieOrbital_wallSwap
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) (i : ι) {k l : Fin n} (hkl : k < l) {y : Angles}
    (hy : y ∈ unitaryLieRegularAngles) :
    iteratedFDeriv ℝ (roots).card (unitaryWeightedLieOrbital μ F) y
        (fun j => permuteUnitaryAngles (unitaryLieWallSwap i k l) (directions j)) =
      -collisionDerivative ι n 0 (unitaryWeightedLieOrbital μ F) y := by
  let g := unitaryWeightedLieOrbital μ F
  let s := unitaryLieWallSwap i k l
  let P := permuteUnitaryAnglesLinear s
  have hpre : IsOpen (P ⁻¹' unitaryLieRegularAngles) :=
    isOpen_unitaryLieRegularAngles.preimage P.continuous
  have hxy : P (P.symm y) ∈ unitaryLieRegularAngles := by simpa only [P.apply_symm_apply] using hy
  have hg : ContDiffOn ℝ ∞ g unitaryLieRegularAngles :=
    fun _ hz => (contDiffAt_unitaryWeightedLieOrbital μ hF hS hz).contDiffWithinAt
  have hc := collisionDerivative_comp_permuteUnitaryAngles s (0 : Angles)
    isOpen_unitaryLieRegularAngles hg (θ := P.symm y) hxy
  have hchain := P.iteratedFDerivWithin_comp_right g isOpen_unitaryLieRegularAngles.uniqueDiffOn
    hxy (roots).card
  rw [iteratedFDerivWithin_of_isOpen _ hpre hxy,
    iteratedFDerivWithin_of_isOpen _ isOpen_unitaryLieRegularAngles hxy] at hchain
  change iteratedFDeriv ℝ (roots).card (g ∘ P) (P.symm y) directions =
    unitaryCollisionOrientation s (0 : Angles) • collisionDerivative ι n 0 g (P (P.symm y)) at hc
  rw [hchain, P.apply_symm_apply, unitaryCollisionOrientation_wallSwap_zero i hkl,
    neg_one_smul] at hc
  exact hc

private theorem unitaryLieChamberJet_wallSwap_collisionDirections
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) (i : ι) {k l : Fin n} (hkl : k < l)
    (w : Orderings) {x : Angles} (hx : x ∈ closure (unitaryLieAngleChamber w)) :
    unitaryLieChamberJet μ F w (roots).card x
        (fun j => permuteUnitaryAngles (unitaryLieWallSwap i k l) (directions j)) =
      -unitaryLieChamberCollisionJet μ F w x := by
  have : NeBot (𝓝[unitaryLieAngleChamber w] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h := tendsto_unitaryLieChamberJet μ hF hS w (roots).card hx
  have ht (v : Fin (roots).card → Angles) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (roots).card => Angles) ℂ v).continuous.tendsto
      (unitaryLieChamberJet μ F w (roots).card x)).comp h
  refine tendsto_nhds_unique_of_eventuallyEq (ht _) (ht directions).neg ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  exact iteratedFDeriv_unitaryWeightedLieOrbital_wallSwap μ hF hS i hkl
    (unitaryLieAngleChamber_subset_regular w hy)

/-- Full collision evaluations from incident chambers agree at a simple wall. -/
theorem unitaryLieChamberCollisionJet_eq_of_simpleWall
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) {i : ι} {k l : Fin n} (hkl : k < l)
    {x : Angles} (hx : x ∈ unitaryLieSimpleWall i k l)
    (hball : x ∈ Metric.ball (0 : Angles) Real.pi) (w w' : Orderings)
    (hw : x ∈ closure (unitaryLieAngleChamber w))
    (hw' : x ∈ closure (unitaryLieAngleChamber w')) :
    unitaryLieChamberCollisionJet μ F w x = unitaryLieChamberCollisionJet μ F w' x := by
  have h := unitaryLieChamberJet_sub_wallSwap μ hF hS hkl hx hball w w' hw hw' directions
  simp only [sub_apply,
    unitaryLieChamberJet_wallSwap_collisionDirections μ hF hS i hkl w hw,
    unitaryLieChamberJet_wallSwap_collisionDirections μ hF hS i hkl w' hw'] at h
  change -unitaryLieChamberCollisionJet μ F w x - -unitaryLieChamberCollisionJet μ F w' x =
    unitaryLieChamberCollisionJet μ F w x - unitaryLieChamberCollisionJet μ F w' x at h
  linear_combination (-1 / 2 : ℂ) * h

end

end Langlands.RealReductive
