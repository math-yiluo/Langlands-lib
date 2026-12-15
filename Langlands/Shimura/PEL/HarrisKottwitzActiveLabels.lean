import Langlands.Shimura.PEL.HarrisKottwitzOrbitRepresentatives
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointIndex

/-! # Removing double cosets of total coefficient zero -/
noncomputable section

open MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open scoped BigOperators ENNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

set_option backward.isDefEq.respectTransparency.types false
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
variable {D} {p : ℕ}
local notation "G" => (σ).PrimeToPoints p
variable (U : TameLevel D p) {k : Type} [Field k] (s : Finset G) (w : G → k) (ι : k →+* ℂ)
local notation "J" => U.inverseOpposite.subgroup
local notation "π" => DoubleCoset.mk J J
local notation "F" => awayHeckeCombinationTest D U s w ι
local notation "test" => fun g : G => awayDoubleCosetTest D U (MulOpposite.op g⁻¹)

/-- Labels whose double coset has nonzero combined coefficient. -/
def activeLabels : Finset s := by
  classical
  exact Finset.univ.filter fun g : s => F g.val ≠ 0

theorem mem_activeLabels (g : s) : g ∈ activeLabels U s w ι ↔ F g.val ≠ 0 := by
  classical
  simp [activeLabels]

open Classical in
theorem awayDoubleCosetTest_indicator (g x : G) :
    (test) g x = if π g = π x then 1 else 0 := by
  change orbitLevelTest U.inverseOpposite g⁻¹⁻¹ x = _
  rw [inv_inv]
  have h : orbitLevelTest U.inverseOpposite g x ≠ 0 ↔ π g = π x := by
    rw [orbitLevelTest_ne_zero_iff, DoubleCoset.eq]
    exact ⟨fun ⟨l, r, e⟩ => ⟨l.val, l.property, r.val, r.property, e⟩,
      fun ⟨l, hl, r, hr, e⟩ => ⟨⟨l, hl⟩, ⟨r, hr⟩, e⟩⟩
  split
  · exact orbitLevelTest_one _ _ _ (h.mpr ‹_›)
  · exact not_ne_iff.mp (mt h.mp ‹_›)

private theorem awayTest_sum (x : G) : F x = ∑ g : s, ι (w g.val) * (test) g.val x := by
  rw [awayHeckeCombinationTest_apply, ← Finset.sum_coe_sort]

open Classical in
theorem awayTest_sum_fibre (x : G) : F x = ∑ g : s with π g.val = π x, ι (w g.val) := by
  rw [awayTest_sum, Finset.sum_filter]
  simp only [awayDoubleCosetTest_indicator, mul_ite, mul_one, mul_zero]

/-- Any summand constant on the labels of a cancelled double coset may
be summed over the active labels alone. -/
theorem sum_activeLabels (v : s → ℂ)
    (hv : ∀ g h : s, F h.val = 0 → g.val ∈ DoubleCoset.doubleCoset h.val J J → v g = v h) :
    (∑ g : s, ι (w g.val) * v g) = ∑ g ∈ activeLabels U s w ι, ι (w g.val) * v g := by
  classical
  let q : s → DoubleCoset.Quotient (J : Set G) J := fun g => π g.val
  let B := Finset.univ.image q
  have hB : ∀ g ∈ (Finset.univ : Finset s), q g ∈ B := fun g hg => Finset.mem_image_of_mem q hg
  unfold activeLabels
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hB, ← Finset.sum_fiberwise_of_maps_to hB
    (fun g => if F g.val ≠ 0 then ι (w g.val) * v g else 0)]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hb
  have he : ∀ g ∈ Finset.univ.filter (fun g => q g = q h),
      g.val ∈ DoubleCoset.doubleCoset h.val J J := by
    intro g hg
    exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (Finset.mem_filter.mp hg).2.symm)
  by_cases hh : F h.val = 0
  · calc
      _ = ∑ g : s with q g = q h, ι (w g.val) * v h := by
        exact Finset.sum_congr rfl fun g hg => congrArg _ (hv g h hh (he g hg))
      _ = 0 := by rw [← Finset.sum_mul]; exact (congrArg (· * v h)
        ((awayTest_sum_fibre U s w ι h.val).symm.trans hh)).trans (zero_mul _)
      _ = _ := by
        symm
        exact Finset.sum_eq_zero fun g hg => ite_eq_right (not_not.mpr
          ((awayHeckeCombinationTest_eq_of_mem s w ι (he g hg)).trans hh))
  · exact Finset.sum_congr rfl fun g hg => (ite_eq_left
      ((awayHeckeCombinationTest_eq_of_mem s w ι (he g hg)).trans_ne hh)).symm

theorem awayTest_sum_active (x : G) :
    F x = ∑ g ∈ activeLabels U s w ι, ι (w g.val) * (test) g.val x := by
  rw [awayTest_sum]
  apply sum_activeLabels
  intro g h _ hg
  rw [awayDoubleCosetTest_indicator, awayDoubleCosetTest_indicator,
    ← DoubleCoset.eq.mpr (DoubleCoset.mem_doubleCoset.mp hg)]

end Langlands.Shimura.PEL.KottwitzPointCount
