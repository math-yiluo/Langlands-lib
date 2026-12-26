import Langlands.Stabilization.Ordinary.Spectral.CentralDecay
import Langlands.Stabilization.Geometric.LocalOrbitalSpace
import Langlands.HarmonicAnalysis.Distribution.RenardConvolutionDensityProof

/-! # Distribution values of compact central averages at a fixed height -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type*} [AddCommGroup B] (D : HeightChart G B) {Z : Subgroup G} [Z.Normal]
  [MeasurableSpace Z] [BorelSpace Z] (ω : SmoothUnitaryCharacter Z) (dz : Measure Z)
  [dz.IsHaarMeasure] (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : B, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

/-- The central translations carrying height `x` to height `b`. -/
def shiftFibre (Z : Subgroup G) (x b : B) : Set Z :=
  {z | x + D.linear (Additive.ofMul z.val) = b}

include hD in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] in
theorem isCompact_shiftFibre (x b : B) : IsCompact (shiftFibre D Z x b) := by
  rw [Subtype.isCompact_iff]
  convert hD (b - x) using 1
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, eq_sub_of_add_eq' hz⟩
  · rintro ⟨hz, he⟩
    refine ⟨⟨g, hz⟩, ?_, rfl⟩
    change D.linear (Additive.ofMul g) = b - x at he
    change x + D.linear (Additive.ofMul g) = b
    rw [he, add_sub_cancel]

/-- The character restricted to a compact fibre, extended by zero. -/
def shiftWeight (x b : B) : SchwartzBruhat Z :=
  ⟨fun z => point b (x + D.linear (Additive.ofMul z.val)) * (ω z : ℂ), by
    exact ((D.loc.comp_continuous (continuous_subtype_val : Continuous (Subtype.val : Z → G))).comp
      (fun y => point b (x + y))).mul ω.locallyConstant_complex, by
    have hk := isCompact_shiftFibre D hD x b
    refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)
    intro z hz
    by_contra hn
    exact hz (by simp [point, show x + D.linear (Additive.ofMul z.val) ≠ b from hn])⟩

/-- A Schwartz–Bruhat test in the group and central variables jointly. -/
def shiftKernel (x b : B) (f : SchwartzBruhat G) : SchwartzBruhat (G × Z) :=
  SchwartzBruhat.compLeftInverse (SchwartzBruhat.tensor f (shiftWeight D ω hD x b))
    (fun p => (p.2.val * p.1, p.2)) (fun p => (p.2.val⁻¹ * p.1, p.2))
    (by fun_prop) (by fun_prop) (by intro p; simp)

theorem shiftKernel_partial (x b : B) (f : SchwartzBruhat G) :
    SchwartzBruhat.partialIntegral (shiftKernel D ω hD x b (D.compactCut (point b) f)) dz =
    D.slice x (centralCompactAverage D ω dz hZ hc hD (D.compactCut (point b) f)).val := by
  apply Hecke.TestFunction.ext
  intro g
  change (∫ z, D.compactCut (point b) f (z.val * g) * shiftWeight D ω hD x b z ∂dz) =
    point x (D.height g) * ∫ z : Z, (ω z : ℂ) * D.compactCut (point b) f (z.val * g) ∂dz
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change (point b (D.height (z.val * g)) * f (z.val * g)) *
    (point b (x + D.linear (Additive.ofMul z.val)) * (ω z : ℂ)) =
    point x (D.height g) * ((ω z : ℂ) * (point b (D.height (z.val * g)) * f (z.val * g)))
  rw [height_mul_left]
  by_cases he : D.height g + D.linear (Additive.ofMul z.val) = b
  · by_cases hg : D.height g = x
    · rw [← hg]; simp [point, he, mul_comm]
    have hn : x + D.linear (Additive.ofMul z.val) ≠ b := fun h => hg (add_right_cancel (he.trans h.symm))
    simp [point, hn, hg]
  · simp [point, he]

omit [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [Z.Normal] in
theorem distribution_shiftKernel (x b : B) (f : SchwartzBruhat G) (U : Distribution G)
    (hU : ∀ (z : Z) g, U (TestFunction.leftTranslate z.val g) = (ω z : ℂ) * U g) :
    U (SchwartzBruhat.partialIntegral (shiftKernel D ω hD x b f) dz) =
      dz.real (shiftFibre D Z x b) • U f := by
  rw [Distribution.distribution_partialIntegral,
    ← integral_indicator_const (U f) (isCompact_shiftFibre D hD x b).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  have he : SchwartzBruhat.sliceFst (shiftKernel D ω hD x b f) z =
      shiftWeight D ω hD x b z • TestFunction.leftTranslate (z⁻¹ : Z).val f := by
    apply Hecke.TestFunction.ext
    intro g
    change f (z.val * g) * shiftWeight D ω hD x b z =
      shiftWeight D ω hD x b z * f ((z⁻¹ : Z).val⁻¹ * g)
    rw [Subgroup.coe_inv, inv_inv, mul_comm]
  rw [he, map_smul, smul_eq_mul, hU, SmoothUnitaryCharacter.complex_inv]
  change (point b (x + D.linear (Additive.ofMul z.val)) * (ω z : ℂ)) *
      ((ω z : ℂ)⁻¹ * U f) = _
  rw [mul_assoc, ← mul_assoc (ω z : ℂ), mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
  by_cases hz : z ∈ shiftFibre D Z x b
  · rw [Set.indicator_of_mem hz]
    simp [point, show x + D.linear (Additive.ofMul z.val) = b from hz]
  · rw [Set.indicator_of_notMem hz]
    simp [point, show x + D.linear (Additive.ofMul z.val) ≠ b from hz]

omit [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] [Z.Normal] in
theorem shiftFibre_mass {Q : Type*} {q : B → Q} (hq : IsHeightProjection D Z q)
    {x b : B} (h : q x = q b) :
    dz.real (shiftFibre D Z x b) = dz.real (shiftFibre D Z 0 0) := by
  obtain ⟨z, rfl⟩ := (hq _ _).mp h
  have he : (fun w => z * w) ⁻¹' shiftFibre D Z x (x + D.linear (Additive.ofMul z.val)) =
      shiftFibre D Z 0 0 := by
    ext w
    simp only [Set.mem_preimage, shiftFibre, Set.mem_ofPred_eq, Subgroup.coe_mul,
      ofMul_mul, map_add, ← add_assoc, add_eq_left, zero_add]
  unfold Measure.real
  rw [← he, measure_preimage_mul]

theorem distribution_centralAverage_cut {Q : Type*} {q : B → Q} (hq : IsHeightProjection D Z q)
    (x b : B) (f : SchwartzBruhat G) (U : Distribution G)
    (hU : ∀ (z : Z) g, U (TestFunction.leftTranslate z.val g) = (ω z : ℂ) * U g) :
    U (D.slice x (centralCompactAverage D ω dz hZ hc hD (D.compactCut (point b) f)).val) =
      dz.real (shiftFibre D Z 0 0) •
        ({y | q x = q y}.indicator (fun y => U (D.compactCut (point y) f)) b) := by
  rw [← shiftKernel_partial, distribution_shiftKernel D ω dz hD _ _ _ _ hU]
  by_cases he : q x = q b
  · rw [shiftFibre_mass D dz hq he, Set.indicator_of_mem (show b ∈ {y | q x = q y} from he)]
  · have hem : shiftFibre D Z x b = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => he ((hq _ _).mpr ⟨z, hz⟩)
    rw [hem, Set.indicator_of_notMem (show b ∉ {y | q x = q y} from he)]
    simp

/-- The counting sum of the ordinary coefficients over one coset is multiplied
by the Haar volume of the subgroup of central elements of linear height zero. -/
theorem distribution_centralAverage {Q : Type*} {q : B → Q} (hq : IsHeightProjection D Z q)
    (x : B) (f : SchwartzBruhat G) (U : Distribution G)
    (hU : ∀ (z : Z) g, U (TestFunction.leftTranslate z.val g) = (ω z : ℂ) * U g) :
    U (D.slice x (centralCompactAverage D ω dz hZ hc hD f).val) =
      dz.real (shiftFibre D Z 0 0) •
        ∑' b : {y | q x = q y}, U (D.compactCut (point b.val) f) := by
  classical
  let A := finite_height_image D (TestFunction.isCompact_support f)
  let F (b : B) := D.compactCut (point b) f
  have hfin (g : G) (hg : f g ≠ 0) : D.height g ∈ A.toFinset :=
    A.mem_toFinset.mpr ⟨g, hg, rfl⟩
  have hzero (b : B) (hb : b ∉ A.toFinset) : F b = 0 := by
    apply Hecke.TestFunction.ext
    intro g
    change point b (D.height g) * f g = 0
    by_cases hg : f g = 0
    · rw [hg, mul_zero]
    have he : D.height g ≠ b := fun e => hb (e ▸ hfin g hg)
    simp [point, he]
  have hsum : f = ∑ b ∈ A.toFinset, F b := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext g
    rw [Finset.sum_apply]
    change f g = ∑ b ∈ A.toFinset, point b (D.height g) * f g
    by_cases hg : f g = 0
    · simp [hg]
    rw [Finset.sum_eq_single_of_mem _ (hfin g hg)]
    · simp [point]
    · intro b _ hb
      simp [point, Ne.symm hb]
  let V := U.comp ((D.slice x).comp ((centralCompact D Z ω.toMonoidHom).subtype.comp
    (centralCompactAverage D ω dz hZ hc hD)))
  change V f = dz.real (shiftFibre D Z 0 0) • ∑' b : {y | q x = q y}, U (F b.val)
  rw [tsum_subtype {y | q x = q y} (fun b => U (F b)), tsum_eq_sum (s := A.toFinset)]
  · conv_lhs => rw [hsum, map_sum]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => distribution_centralAverage_cut D ω dz hZ hc hD hq x b f U hU
  · intro b hb
    simp [Set.indicator, hzero b hb]

end Langlands.Stabilization.Ordinary.Spectral
