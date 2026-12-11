import Langlands.Representation.RealReductive.UnitaryBlockOrbitalProducts
import Langlands.Representation.RealReductive.UnitaryBlockPlaneWaves
import Langlands.Representation.RealReductive.UnitaryLieIdentityLimit

/-! # The collision limit on localized plane waves in unitary block coordinates -/

noncomputable section

open Filter Function Langlands.Analysis TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "B" => UnitaryBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "sig" b:max => unitaryClusterSignature (a b.1) (p b.1) b.2
local notation "One" => (PUnit : Type)
local notation "A" b:max => ProductMatrices One (k b)
local notation "X" => UnitaryBlockAngles a
local notation "M" => UnitaryProductBlockMatrices a
local notation "e" => unitaryBlockSingletonAngleEquiv a

/-- The product of the trace-normalized identity coefficients of the eigenvalue blocks. -/
def unitaryBlockTraceCollisionMass : ℂ :=
  ∏ b : B, unitaryLiePositiveChamberTraceMass (k b) (fun _ : One ↦ sig b)

/-- Regular block angles approaching zero project to regular singleton angles approaching zero. -/
theorem tendsto_unitaryBlockSingletonAngleEquiv (b : B) :
    Tendsto (fun x : X ↦ e x b) (𝓝[{x | unitaryBlockLinearVandermonde a x ≠ 0}] (0 : X))
      (𝓝[unitaryLieRegularAngles] 0) := by
  have hc : Continuous (fun x : X ↦ e x b) := (continuous_apply b).comp (e).continuous
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := hc.continuousAt (x := (0 : X))
    rw [ContinuousAt] at h
    simpa only [map_zero, Pi.zero_apply] using h.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun x hx ↦
      (unitaryBlockLinearVandermonde_ne_zero_iff a x).mp hx b

variable [DecidableEq ι]

/-- A product-localized plane wave with cutoffs equal to one at zero has
the product of the singleton trace collision masses as its collision limit. -/
theorem tendsto_unitaryBlockCollisionDerivative_planeWave {K : ∀ b : B, Compacts (A b)}
    (χ : ∀ b, 𝓓_{K b}(A b, ℂ)) (hχ : ∀ b, χ b 0 = 1) (ξ : M →L[ℝ] ℝ) :
    Tendsto (unitaryBlockCollisionDerivative a
      (unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
        (fixedSupportPlaneWaveTest ξ (unitaryBlockProductCutoff a χ))))
      (𝓝[{x | unitaryBlockLinearVandermonde a x ≠ 0}] (0 : X))
      (𝓝 (unitaryBlockTraceCollisionMass a p)) := by
  let F (b : B) := fixedSupportPlaneWaveTest (unitaryBlockRestrictCovector a b ξ) (χ b)
  let I (b : B) := collisionDerivative One (k b) 0
    (unitaryWeightedLieOrbital (unitarySingletonTraceHaar (k b) (sig b)) (F b))
  have hdec : (fun a b : One ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq One) := Subsingleton.elim _ _
  have h (b : B) : Tendsto (I b) (𝓝[unitaryLieRegularAngles] 0)
      (𝓝 (unitaryLiePositiveChamberTraceMass (k b) (fun _ : One ↦ sig b))) := by
    have hF : F b 0 = 1 := by simp [F, planeWave, hχ]
    have hμ := hasTraceDensity_signatureTraceHaar_product (n := k b) (fun _ : One ↦ sig b)
    have ht := tendsto_unitaryLieCollisionDerivative (unitarySingletonTraceHaar (k b) (sig b))
        zero_lt_one hμ (F b).contDiff (F b).hasCompactSupport
    rw [hdec] at ht
    simpa only [I, Complex.ofReal_one, one_mul, hF, mul_one] using ht
  have hprod := tendsto_finsetProd (Finset.univ : Finset B)
    (fun b _ ↦ (h b).comp (tendsto_unitaryBlockSingletonAngleEquiv a b))
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin
    (s := {x : X | unitaryBlockLinearVandermonde a x ≠ 0})] with x hx
  change (∏ b, I b (e x b)) = unitaryBlockCollisionDerivative a
    (unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
      (fixedSupportPlaneWaveTest ξ (unitaryBlockProductCutoff a χ))) x
  rw [fixedSupportPlaneWaveTest_unitaryBlockProductCutoff]
  exact (unitaryBlockCollisionDerivative_weighted_prod_singleton a p (fun b ↦ (F b : A b → ℂ))
    (fun b ↦ (F b).contDiff) (fun b ↦ (F b).hasCompactSupport) hx).symm

end Langlands.RealReductive
