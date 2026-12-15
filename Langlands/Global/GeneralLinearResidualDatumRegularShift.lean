import Langlands.Global.GeneralLinearResidualDatumWeightedShift
import Langlands.Global.GeneralLinearResidualIntervalRegularShift
import Langlands.Global.GeneralLinearResidualIntervalCoefficientGrowth

/-! # Moving weighted entries on regular strips -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual

/-- Holomorphic slices with a measurable, polynomially bounded unweighted coefficient. -/
def IsRegularCoefficientStrip {k : ℕ} {m d : Fin k → ℕ} {u : IntervalCentreEuclideanSpace m d}
    (hu : ‖u‖ = 1) (b a : ℝ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) : Prop :=
  (∀ᵐ w, DifferentiableOn ℂ (g w) (Icc b a ×ℂ univ)) ∧ Measurable (Function.uncurry g) ∧
    HasIntervalCentreStripGrowth hu b a g

theorem IsRegularCoefficientStrip.wall {k : ℕ} {m d : Fin k → ℕ} {u : IntervalCentreEuclideanSpace m d}
    {hu : ‖u‖ = 1} {b a : ℝ} {g : (ℝ ∙ u)ᗮ → ℂ → ℂ} (hg : IsRegularCoefficientStrip hu b a g)
    {r : ℝ} (hr : r ∈ Icc b a) : IsPolynomiallyBoundedCoefficient (intervalCentreWallIntegrand hu g r) := by
  obtain ⟨_, hgm, M, N, hM, h⟩ := hg
  let e := unitLineCoordinates u hu
  have he : Measurable e.symm := e.symm.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measurable (fun y : IntervalCentreEuclideanSpace m d =>
      ((e.symm y).1, (r : ℂ) + (e.symm y).2 * I)) := (measurable_fst.comp he).prodMk (by fun_prop)
  refine ⟨hgm.comp hmap, M, N, hM, fun y => ?_⟩
  let v := e.symm y
  let ζ : ℂ := r + v.2 * I
  have hζre : ζ.re = r := by simp [ζ]
  have hζim : ζ.im = v.2 := by simp [ζ]
  have hb := h v.1 ζ (hζre.symm ▸ hr)
  rw [hζim, show unitLineCoordinates u hu (v.1, v.2) = y from e.apply_symm_apply y] at hb
  exact hb

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    (i : Fin C.l) (D : HeightIntervalChart b) {f : (Fin b → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "eD" => intervalCentreEuclideanEquiv D.m D.d D.hm

theorem weightedEntry_one_mem {A : Prop} (hA : A) (hk : D.k = 1) (x : D.Centre)
    (τ : Equiv.Perm (Fin b)) (g : E → ℂ) : C.weightedEntry i D f x τ g ∈ intervalGramSpan b A := by
  have hsub := (subsingleton_intervalParameterSlice_iff D.m D.d D.hk D.hm D.hd).mpr hk
  let : Subsingleton D.Centre := (intervalParameterSliceEquiv D.m D.d D.hm).injective.subsingleton
  let : Subsingleton (IntervalCentreEuclideanSpace D.m D.d) := (eD).symm.injective.subsingleton
  rw [Subsingleton.elim x 0, weightedEntry]
  exact D.planeEntry_zero_mem (fun _ => hA) τ Integrable.of_subsingleton

include hf hs hD

theorem weightedEntry_regular (x : D.Centre) {u : E} {hu : ‖u‖ = 1} {l r : ℝ}
    (hlr : l ≤ r) (τ : Equiv.Perm (Fin b)) {g : (ℝ ∙ u)ᗮ → ℂ → ℂ}
    (hg : IsRegularCoefficientStrip hu l r g) :
    C.weightedEntry i D f (x + r • (eD).symm u) τ (intervalCentreWallIntegrand hu g r) =
      C.weightedEntry i D f (x + l • (eD).symm u) τ (intervalCentreWallIntegrand hu g l) := by
  let G := fun (w : (ℝ ∙ u)ᗮ) ζ => C.laplaceWeight f i (D.lineParameter x u w ζ) * g w ζ
  have hG : IsRegularIntervalStrip hu l r G :=
    C.laplaceWeight_mul_strip hf hs i D hD x hu hg.1 hg.2.1 hg.2.2
  have hw (s : ℝ) : D.wallEntry x hu τ G s =
      C.weightedEntry i D f (x + s • (eD).symm u) τ (intervalCentreWallIntegrand hu g s) := by
    rw [D.wallEntry_eq_planeEntry, weightedEntry]
    congr 1
    funext v
    simp only [intervalCentreWallIntegrand, weightedPlaneKernel, G, D.lineParameter_eq_planeParameter x hu]
  rw [← hw, ← hw, D.wallEntry_eq_of_regular x τ hG hlr]

theorem weightedEntry_mem_of_regular {A : Prop} (hA : D.k = 1 → A) {u : E} {hu : ‖u‖ = 1}
    {r : ℝ} (hr : 0 ≤ r) (τ : Equiv.Perm (Fin b)) {g : (ℝ ∙ u)ᗮ → ℂ → ℂ}
    (hg : IsRegularCoefficientStrip hu 0 r g) :
    C.weightedEntry i D f (r • (eD).symm u) τ (intervalCentreWallIntegrand hu g r) ∈ intervalGramSpan b A := by
  have he := C.weightedEntry_regular i D hf hs hD 0 hr τ hg
  simp only [zero_smul, zero_add] at he
  rw [he]
  obtain ⟨hm, M, N, hM, hb⟩ := hg.wall (r := 0) ⟨le_rfl, hr⟩
  exact C.weightedPlane_zero_mem hf hs i D hD hA τ hm.aestronglyMeasurable hM N hb

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
