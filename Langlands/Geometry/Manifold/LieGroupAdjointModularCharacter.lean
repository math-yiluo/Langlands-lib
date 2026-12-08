import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.Global.LocalModularCharacter.ChartEstimates
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The modular character of a real Lie group in terms of its adjoint action -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

set_option autoImplicit false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]

local notation "e" => extChartAt I (1 : G)
local notation "o" => e (1 : G)

/-- The extended identity chart translated to send the identity to zero. -/
def centeredIdentityChart : OpenPartialHomeomorph G E :=
  (chartAt H (1 : G)).trans
    (I.toHomeomorph.trans (Homeomorph.addRight (-o))).toOpenPartialHomeomorph

local notation "φ" => centeredIdentityChart (G := G) I

theorem centeredIdentityChart_apply (x : G) : φ x = e x - o := by
  change e x + -o = _
  rw [sub_eq_add_neg]

theorem centeredIdentityChart_symm_apply (y : E) : (φ).symm y = (e).symm (y + o) := by
  change (chartAt H (1 : G)).symm (I.symm (y + -(-o))) = _
  rw [neg_neg]
  rfl

theorem one_mem_centeredIdentityChart_source : (1 : G) ∈ (φ).source := by
  change (1 : G) ∈ (chartAt H (1 : G)).source ∩ _
  exact ⟨mem_chart_source H 1, mem_univ _⟩

theorem centeredIdentityChart_one : φ (1 : G) = 0 := by
  rw [centeredIdentityChart_apply, sub_self]

variable [LieGroup I ∞ G]

private theorem hasStrictFDerivAt_law_centeredIdentityChart :
    ∃ L : E × E →L[ℝ] E,
      HasStrictFDerivAt (fun p : E × E => φ ((φ).symm p.1 * (φ).symm p.2)) L 0 ∧
      ∀ w, L (0, w) = w := by
  let m : E × E → E := fun p => e ((e).symm p.1 * (e).symm p.2)
  have h := (contMDiffAt_iff.mp ((contMDiff_mul (G := G) I ∞).contMDiffAt
    (x := ((1 : G), (1 : G))))).2
  have hm : ContDiffAt ℝ ∞ m (o, o) := by
    have hfun : writtenInExtChartAt (I.prod I) I ((1 : G), 1) (fun p ↦ p.1 * p.2) = m := by
      rw [writtenInExtChartAt, extChartAt_prod, mul_one]
      rfl
    change ContDiffWithinAt ℝ ∞
      (writtenInExtChartAt (I.prod I) I ((1 : G), 1) (fun p ↦ p.1 * p.2))
      (range (I.prod I)) (extChartAt (I.prod I) ((1 : G), 1) ((1 : G), 1)) at h
    rwa [hfun, (I.prod I).range_eq_univ, contDiffWithinAt_univ, extChartAt_prod] at h
  let L := fderiv ℝ m (o, o)
  have hstrict : HasStrictFDerivAt (fun p : E × E => φ ((φ).symm p.1 * (φ).symm p.2)) L 0 := by
    have hshift := (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : E × E)).add_const (o, o)
    have hbase : HasStrictFDerivAt m L (id (0 : E × E) + (o, o)) := by
      simpa only [id_eq, zero_add] using hm.hasStrictFDerivAt (by simp)
    have hcomp := (hbase.comp 0 hshift).sub_const o
    simpa only [id_eq, zero_add, ContinuousLinearMap.comp_id, centeredIdentityChart_apply,
      centeredIdentityChart_symm_apply, Prod.fst_add, Prod.snd_add, m] using hcomp
  refine ⟨L, hstrict, fun w => ?_⟩
  let J := ContinuousLinearMap.inr ℝ E E
  have hr := hstrict.hasFDerivAt.comp 0 J.hasFDerivAt
  have h1 := one_mem_centeredIdentityChart_source (G := G) I
  have h0 := centeredIdentityChart_one (G := G) I
  have h0t : (0 : E) ∈ (φ).target := h0 ▸ (φ).map_source h1
  have hsymm0 : (φ).symm 0 = (1 : G) := h0 ▸ (φ).left_inv h1
  have heq : (fun z : E => φ ((φ).symm 0 * (φ).symm z)) =ᶠ[𝓝 0] id := by
    filter_upwards [(φ).open_target.mem_nhds h0t] with z hz
    rw [hsymm0, one_mul, (φ).right_inv hz, id_eq]
  have hr' : HasFDerivAt (fun z : E => φ ((φ).symm 0 * (φ).symm z)) (L.comp J) 0 :=
    hr.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact congrArg (fun A : E →L[ℝ] E => A w)
    (hr'.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq heq))

private theorem hasFDerivAt_conjugation_centeredIdentityChart (g : G) :
    HasFDerivAt (fun y : E => φ (g * (φ).symm y * g⁻¹))
      (groupTangentConjugation I g : E →L[ℝ] E) 0 := by
  let f : G → G := fun x => g * x * g⁻¹
  let A : E →L[ℝ] E := groupTangentConjugation I g
  change HasFDerivAt _ A 0
  have hg : f 1 = 1 := by simp [f]
  have hd : MDifferentiableAt I I f 1 := mdifferentiableAt_conjugation I g 1
  have h : HasFDerivWithinAt (writtenInExtChartAt I I 1 f) A (range I) o := by
    have hA : A = fderivWithin ℝ (writtenInExtChartAt I I 1 f) (range I) o := hd.mfderiv_abuse
    rw [hA]
    exact hd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  rw [I.range_eq_univ, hasFDerivWithinAt_univ, writtenInExtChartAt, hg] at h
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add_const o
  have hbase : HasFDerivAt (e ∘ f ∘ (e).symm) A (id (0 : E) + o) := by
    simpa only [id_eq, zero_add] using h
  have hcomp := (hbase.comp 0 hshift).sub_const o
  simpa only [id_eq, zero_add, ContinuousLinearMap.comp_id, centeredIdentityChart_apply,
    centeredIdentityChart_symm_apply, comp_apply, f] using hcomp

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [LieGroup I ∞ G] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem coe_addEquivAddHaarChar_toContinuousAddEquiv [MeasurableSpace E] [BorelSpace E]
    (A : E ≃L[ℝ] E) :
    (addEquivAddHaarChar A.toContinuousAddEquiv : ℝ) = |A.toLinearEquiv.toLinearMap.det| := by
  let μ : Measure E := addHaar
  let B := ball (0 : E) 1
  have hB : 0 < μ.real B :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have h := congrArg (fun ν : Measure E => ν.real B)
    (addEquivAddHaarChar_smul_eq_comap μ A.toContinuousAddEquiv)
  change ((addEquivAddHaarChar A.toContinuousAddEquiv) • μ).real B =
    (μ.comap A.toHomeomorph).real B at h
  rw [measureReal_nnreal_smul_apply] at h
  simp only [measureReal_def] at h
  rw [A.toHomeomorph.measurableEmbedding.comap_apply,
    show (⇑A.toHomeomorph : E → E) '' B = A.toLinearEquiv.toLinearMap '' B by rfl,
    addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  exact mul_right_cancel₀ hB.ne' h

private theorem modularCharacter_le_absDet_groupTangentConjugation (g : G) :
    (modularCharacter g : ℝ) ≤ |(groupTangentConjugation I g).toLinearMap.det| := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let A : E ≃L[ℝ] E :=
    (groupTangentConjugationLieEquiv I g).toLinearEquiv.toContinuousLinearEquiv
  obtain ⟨L, hL, hLid⟩ := hasStrictFDerivAt_law_centeredIdentityChart (G := G) I
  have h := Langlands.Global.LocalModularCharacter.modularCharacter_le_of_chart_real φ
    (one_mem_centeredIdentityChart_source I) (centeredIdentityChart_one I) hL hLid
    g A (hasFDerivAt_conjugation_centeredIdentityChart I g) A.toContinuousAddEquiv (fun _ => rfl)
  have h' : (modularCharacter g : ℝ) ≤ (addEquivAddHaarChar A.toContinuousAddEquiv : ℝ) := h
  rw [coe_addEquivAddHaarChar_toContinuousAddEquiv A] at h'
  exact h'

/-- For a boundaryless real Lie group, the modular character is the absolute
determinant of the derivative of conjugation at the identity. -/
theorem modularCharacter_eq_absDet_groupTangentConjugation (g : G) :
    (modularCharacter g : ℝ) = |(groupTangentConjugation I g).toLinearMap.det| := by
  apply le_antisymm (modularCharacter_le_absDet_groupTangentConjugation I g)
  by_contra! h
  have hInv := modularCharacter_le_absDet_groupTangentConjugation I g⁻¹
  have hpos : 0 < (modularCharacter g⁻¹ : ℝ) := modularCharacterFun_pos g⁻¹
  have hdet :
      (groupTangentConjugation I g).toLinearMap.det *
        (groupTangentConjugation I g⁻¹).toLinearMap.det = 1 := by
    have heq := groupTangentConjugation_mul I g g⁻¹
    rw [mul_inv_cancel, groupTangentConjugation_one] at heq
    have heq' : (groupTangentConjugation I g).toLinearMap.comp
        (groupTangentConjugation I g⁻¹).toLinearMap = LinearMap.id := congrArg
      ContinuousLinearMap.toLinearMap heq.symm
    rw [← LinearMap.det_comp, heq', LinearMap.det_id]
  have hprod : (modularCharacter g : ℝ) * (modularCharacter g⁻¹ : ℝ) = 1 := by
    exact_mod_cast (map_mul modularCharacter g g⁻¹).symm.trans (by simp)
  exact (lt_irrefl (1 : ℝ)) (calc
    1 = (modularCharacter g : ℝ) * (modularCharacter g⁻¹ : ℝ) := hprod.symm
    _ < |(groupTangentConjugation I g).toLinearMap.det| * (modularCharacter g⁻¹ : ℝ) :=
      mul_lt_mul_of_pos_right h hpos
    _ ≤ |(groupTangentConjugation I g).toLinearMap.det| *
        |(groupTangentConjugation I g⁻¹).toLinearMap.det| :=
      mul_le_mul_of_nonneg_left hInv (abs_nonneg _)
    _ = 1 := by rw [← abs_mul, hdet, abs_one])

end Langlands.Geometry.Manifold
