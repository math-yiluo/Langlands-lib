import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.Group.GL.ComplexSphericalPrincipalSeries
import Langlands.Group.GL.MirabolicTailConullProof

/-!
# Compact remainder of a simple intertwining integrand

For any smooth vector, the integrand of a simple reflection agrees outside
a compact ball with the spherical integrand times the vector evaluated at
the argument of the operator. This isolates the spherical factor in a
regularized simple intertwining integral.
-/

noncomputable section

open ValuativeRel Topology MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries Langlands.BushnellKutzko.SplitTypeJacquet

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesIntertwiningTail

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : Fˣ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) {z : Fin (m + 1) → ℂˣ}

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F

/-- The permutation representative followed by the upper root subgroup. -/
def simpleRootPoint {i j : Fin (m + 1)} (hne : i ≠ j) (c : F) : G :=
  (GeneralLinear.permutation (m + 1) F (Equiv.swap i j))⁻¹ * transvectionUnit i j hne c

/-- Subtract the spherical integrand multiplied by the value at `g`. -/
def simpleCorrection {i j : Fin (m + 1)} (hne : i ≠ j)
    (f : PrincipalSeries hϖ m hq z) (g : G) (c : F) : ℂ :=
  value hϖ m f (simpleRootPoint hne c * g) -
    value hϖ m f g * value hϖ m (sphericalSection hϖ m hq z) (simpleRootPoint hne c)

private theorem continuous_value (f : PrincipalSeries hϖ m hq z) :
    Continuous (value hϖ m f) := by
  obtain ⟨K, hK⟩ := f.property
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨(fun k => x * k) '' (K : Set G),
    isOpenMap_mul_left x _ K.isOpen, ⟨1, K.one_mem, mul_one x⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact congrArg (fun v : EquivariantFunctions B
    (Langlands.characterRepresentation (normalizedCharacter hϖ m hq z)) => v.val x)
    (hK ⟨k, hk⟩)

theorem continuous_simpleCorrection {i j : Fin (m + 1)} (hne : i ≠ j)
    (f : PrincipalSeries hϖ m hq z) (g : G) :
    Continuous (simpleCorrection hϖ hq hne f g) := by
  have hroot : Continuous (simpleRootPoint (F := F) hne) :=
    continuous_const.mul (continuous_transvectionUnit i j hne)
  unfold simpleCorrection
  exact ((continuous_value hϖ hq f).comp (hroot.mul_const g)).sub
    (continuous_const.mul ((continuous_value hϖ hq (sphericalSection hϖ m hq z)).comp hroot))

private theorem simpleCorrection_eq_zero_of_lower_fixed {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1) (f : PrincipalSeries hϖ m hq z) (g : G)
    {c : F} (hc : 1 < valuation F c)
    (hf : value hϖ m f (transvectionUnit j i (by omega : j ≠ i) c⁻¹ * g) = value hϖ m f g) :
    simpleCorrection hϖ hq (by omega : i ≠ j) f g c = 0 := by
  have hlt : i < j := by omega
  have hc₀ : c ≠ 0 := fun h => by simp [h] at hc
  have hcpos : 0 < valuation F c := zero_lt_one.trans hc
  have hinv : valuation F c⁻¹ ≤ 1 := by
    rw [map_inv₀, inv_le_one₀ hcpos]
    exact hc.le
  let l := transvectionUnit j i hlt.ne.symm c⁻¹
  let d : Fin (m + 1) → Fˣ :=
    fun r => if r = i then -(Units.mk0 c hc₀)⁻¹ else if r = j then Units.mk0 c hc₀ else 1
  let b : B := ⟨transvectionUnit i j hlt.ne c⁻¹ * Iwasawa.diagonalUnits d,
    mul_mem (UpperTriangularMaximalSolvable.transvection_mem_upper hlt _)
      (diagonalUnits_mem_upperTriangular _ _)⟩
  have hroot : simpleRootPoint (F := F) hlt.ne c = b.val * l :=
    PositiveSpherical.permutation_inv_mul_transvectionUnit hij.symm hc₀
  have hl : l ∈ Kint F m :=
    (CyclicIwahoriSimpleCosets.integralTransvection hlt.ne.symm
      ⟨c⁻¹, (Valuation.mem_integer_iff _ _).mpr hinv⟩).property
  change value hϖ m f (simpleRootPoint hlt.ne c * g) -
    value hϖ m f g * value hϖ m (sphericalSection hϖ m hq z) (simpleRootPoint hlt.ne c) = 0
  rw [hroot, mul_assoc, covariance, ← normalizedCharacter_apply, hf,
    sphericalSection_borel_mul_integral hϖ m hq z b hl]
  ring

/-- At any argument the correction to the spherical tail is compactly
supported, with no restriction on the inducing parameters. -/
theorem hasCompactSupport_simpleCorrection {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : PrincipalSeries hϖ m hq z) (g : G) :
    HasCompactSupport (simpleCorrection hϖ hq (by omega : i ≠ j) f g) := by
  have hne : j ≠ i := by omega
  obtain ⟨K, hK⟩ := f.property
  let lower (t : F) := g⁻¹ * transvectionUnit j i hne t * g
  have hcont : Continuous lower :=
    (continuous_const.mul (continuous_transvectionUnit j i hne)).mul_const g
  have hzer : lower 0 = 1 := by simp [lower, transvectionUnit_zero]
  have hn : lower ⁻¹' (K : Set G) ∈ 𝓝 (0 : F) :=
    (K.isOpen.preimage hcont).mem_nhds (show lower 0 ∈ K by rw [hzer]; exact K.one_mem)
  obtain ⟨γ, hγ, hsmall⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hn
  let R := max 1 γ⁻¹
  refine HasCompactSupport.intro (IsNonarchimedeanLocalField.isCompact_closedBall F R) ?_
  intro c hc
  have hR : R < valuation F c := lt_of_not_ge hc
  have hc₁ : 1 < valuation F c := (le_max_left _ _).trans_lt hR
  have hγinv : γ⁻¹ < valuation F c := (le_max_right _ _).trans_lt hR
  have hvinv : valuation F c⁻¹ < γ := by
    rw [map_inv₀]
    have hn' := (inv_lt_inv₀ (zero_lt_one.trans hc₁)
      (inv_pos.mpr (zero_lt_iff.mpr hγ))).mpr hγinv
    rwa [inv_inv] at hn'
  have hk : lower c⁻¹ ∈ K := hsmall hvinv
  have hright : value hϖ m f (g * lower c⁻¹) = value hϖ m f g :=
    congrArg (fun v : EquivariantFunctions B
      (Langlands.characterRepresentation (normalizedCharacter hϖ m hq z)) => v.val g)
      (hK ⟨lower c⁻¹, hk⟩)
  apply simpleCorrection_eq_zero_of_lower_fixed hϖ hq hij f g hc₁
  have he : g * lower c⁻¹ = transvectionUnit j i hne c⁻¹ * g := by
    dsimp only [lower]
    group
  rwa [he] at hright

variable [MeasurableSpace F] [BorelSpace F]

/-- The compact correction is integrable for every measure finite on compact
sets, including additive Haar measure. -/
theorem integrable_simpleCorrection (μ : Measure F) [IsFiniteMeasureOnCompacts μ]
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (f : PrincipalSeries hϖ m hq z) (g : G) :
    Integrable (simpleCorrection hϖ hq (by omega : i ≠ j) f g) μ :=
  (continuous_simpleCorrection hϖ hq (by omega : i ≠ j) f g).integrable_of_hasCompactSupport
    (hasCompactSupport_simpleCorrection hϖ hq hij f g)

end Langlands.BaseChange.CyclicPrincipalSeriesIntertwiningTail

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIntertwiningTail

/-- Subtracting the spherical tail from the simple integrand of an arbitrary
normalized principal-series vector gives a continuous compactly supported
function on the root coordinate field. -/
def CyclicPrincipalSeriesIntertwiningTailStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : ℕ) {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) {z : Fin (m + 1) → ℂˣ}
    (i j : Fin (m + 1)) (hij : j.val = i.val + 1) (f : PrincipalSeries hϖ m hq z)
    (g : GeneralLinear (m + 1) F),
    Continuous (simpleCorrection hϖ hq (by omega : i ≠ j) f g) ∧
      HasCompactSupport (simpleCorrection hϖ hq (by omega : i ≠ j) f g)

theorem cyclicPrincipalSeriesIntertwiningTail : CyclicPrincipalSeriesIntertwiningTailStatement.{u} := by
  intro F _ _ _ _ m ϖ hϖ q hq z i j hij f g
  exact ⟨continuous_simpleCorrection hϖ hq (by omega : i ≠ j) f g,
    hasCompactSupport_simpleCorrection hϖ hq hij f g⟩

end Langlands.BaseChange
