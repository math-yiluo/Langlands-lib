import Langlands.Representation.Archimedean.CoverSchwartzSpace
import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Representation.RealReductive.CartanDecomposition
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Local cutoffs with mixed Lie derivatives on a finite central cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set Filter
open scoped Topology ContDiff

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)

local notation "a" => (fun g : E => ((R.toUnits (p g)) : 𝔸))
local notation "Γ" => coverLeftRightOneParameter R p

/-- Restrict an ambient function to a region of the cover and extend it by zero. -/
def coverLocalTest (U : Set E) (f : 𝔸 → ℂ) : E → ℂ :=
  U.indicator (f ∘ a)

include hp in
omit [IsTopologicalGroup E] in
private theorem continuous_projectUnit : Continuous a :=
  Units.continuous_val.comp (R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem coverLocalTest_eq_zero_off {U C : Set E} {f : 𝔸 → ℂ}
    (hC : U ∩ a ⁻¹' tsupport f ⊆ C) {g : E} (hg : g ∉ C) :
    R.coverLocalTest p U f g = 0 := by
  by_cases hu : g ∈ U
  · rw [coverLocalTest, indicator_of_mem hu]
    change f (a g) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hg (hC ⟨hu, h⟩))
  · exact indicator_of_notMem hu _

omit [IsTopologicalGroup E] in
/-- The extension is supported in any closed set containing the intersection
of its defining region with the preimage of the ambient support. -/
theorem tsupport_coverLocalTest_subset {U C : Set E} {f : 𝔸 → ℂ} (hC : IsClosed C)
    (hs : U ∩ a ⁻¹' tsupport f ⊆ C) : tsupport (R.coverLocalTest p U f) ⊆ C :=
  closure_minimal (fun _ hx => not_not.mp fun hg => hx (coverLocalTest_eq_zero_off R p hs hg)) hC

include hp in
omit [IsTopologicalGroup E] in
/-- The zero extension is continuous if its support inside the open defining
region lies in a closed subset of that region. -/
theorem continuous_coverLocalTest {U C : Set E} {f : 𝔸 → ℂ} (hU : IsOpen U)
    (hC : IsClosed C) (hCU : C ⊆ U) (hs : U ∩ a ⁻¹' tsupport f ⊆ C)
    (hf : Continuous f) : Continuous (R.coverLocalTest p U f) := by
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ U
  · exact (hf.comp (continuous_projectUnit R p hp)).continuousAt.congr
      (Filter.mem_of_superset (hU.mem_nhds hg) fun _ hx => (indicator_of_mem hx _).symm)
  · exact continuousAt_const.congr
      (Filter.mem_of_superset (hC.isOpen_compl.mem_nhds (fun hx => hg (hCU hx))) fun _ hx =>
        (coverLocalTest_eq_zero_off R p hs hx).symm)

/-- The ambient velocity of a projected left or right exponential orbit. -/
def ambientOrbitDirection : R.lieAlgebra ⊕ R.lieAlgebra → 𝔸 → 𝔸
  | Sum.inl X => fun u => -(X : 𝔸) * u
  | Sum.inr X => fun u => u * (X : 𝔸)

private def ambientMixedDerivative (f : 𝔸 → ℂ) : List (R.lieAlgebra ⊕ R.lieAlgebra) → 𝔸 → ℂ
  | [] => f
  | i :: w => fun u => fderiv ℝ (ambientMixedDerivative f w) u (ambientOrbitDirection R i u)

private theorem contDiff_ambientMixedDerivative {f : 𝔸 → ℂ} (hf : ContDiff ℝ ∞ f)
    (w : List (R.lieAlgebra ⊕ R.lieAlgebra)) : ContDiff ℝ ∞ (ambientMixedDerivative R f w) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
      have hi : ContDiff ℝ ∞ (ambientOrbitDirection R i) := by
        cases i with
        | inl X => exact contDiff_const.mul contDiff_id
        | inr X => exact contDiff_id.mul contDiff_const
      exact (ih.fderiv_right (by simp)).clm_apply hi

private theorem tsupport_ambientMixedDerivative_subset (f : 𝔸 → ℂ)
    (w : List (R.lieAlgebra ⊕ R.lieAlgebra)) : tsupport (ambientMixedDerivative R f w) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih =>
      apply closure_minimal _ isClosed_closure
      intro x hx
      by_contra hn
      have he : ambientMixedDerivative R f w =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn) fun _ hy =>
          image_eq_zero_of_notMem_tsupport fun h => hy (ih h)
      exact hx (by simp [ambientMixedDerivative, he.fderiv_eq])

/-- Evaluate the lifted left or right exponential orbit at the point `x⁻¹ y`. -/
def coverOrbitCurve (i : R.lieAlgebra ⊕ R.lieAlgebra) (xy : E × E) (t : ℝ) : E :=
  let z := xy * Γ i (Multiplicative.ofAdd t)
  z.1⁻¹ * z.2

omit [IsTopologicalGroup E] in
theorem coverOrbitCurve_zero (i : R.lieAlgebra ⊕ R.lieAlgebra) (xy : E × E) :
    coverOrbitCurve R p i xy 0 = xy.1⁻¹ * xy.2 := by
  have h : Multiplicative.ofAdd (0 : ℝ) = 1 := rfl
  simp [coverOrbitCurve, h]

include hp in
/-- The orbit evaluated in the covering group is continuous. -/
theorem continuous_coverOrbitCurve (i : R.lieAlgebra ⊕ R.lieAlgebra) (xy : E × E) :
    Continuous (coverOrbitCurve R p i xy) := by
  have hline (X : R.lieAlgebra) : Continuous (fun t : ℝ => R.coverExp p (t • X)) :=
    (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
  have hΓ : Continuous (fun t : ℝ => Γ i (Multiplicative.ofAdd t)) := by
    cases i with
    | inl X =>
        simpa only [coverLeftRightOneParameter, MonoidHom.comp_apply, MonoidHom.inl_apply,
          R.coverOneParameter_apply p hp] using (hline X).prodMk (continuous_const (y := (1 : E)))
    | inr X =>
        simpa only [coverLeftRightOneParameter, MonoidHom.comp_apply, MonoidHom.inr_apply,
          R.coverOneParameter_apply p hp] using (continuous_const (y := (1 : E))).prodMk (hline X)
  have h : Continuous (fun t : ℝ => xy * Γ i (Multiplicative.ofAdd t)) :=
    continuous_const.mul hΓ
  exact (continuous_fst.comp h).inv.mul (continuous_snd.comp h)

include hp in
/-- After projection to the ambient algebra the initial velocity is the
corresponding left or right ambient direction. -/
theorem hasDerivAt_project_coverOrbitCurve (i : R.lieAlgebra ⊕ R.lieAlgebra) (xy : E × E) :
    HasDerivAt (fun t => a (coverOrbitCurve R p i xy t))
      (ambientOrbitDirection R i (a (xy.1⁻¹ * xy.2))) 0 := by
  cases i with
  | inl X =>
      convert (R.hasDerivAt_toUnits_exp_smul (-X)).mul_const (a (xy.1⁻¹ * xy.2)) using 1
      · funext t
        simp only [coverOrbitCurve, coverLeftRightOneParameter, MonoidHom.comp_apply,
          MonoidHom.inl_apply, Prod.fst_mul, Prod.snd_mul, mul_one, mul_inv_rev, mul_assoc,
          R.coverOneParameter_apply p hp, ← R.coverExp_neg p hp, ← smul_neg,
          map_mul, Units.val_mul, R.project_coverExp p hp]
      · rfl
  | inr X =>
      convert (R.hasDerivAt_toUnits_exp_smul X).const_mul (a (xy.1⁻¹ * xy.2)) using 1
      · funext t
        simp only [coverOrbitCurve, coverLeftRightOneParameter, MonoidHom.comp_apply,
          MonoidHom.inr_apply, Prod.fst_mul, Prod.snd_mul, mul_one, ← mul_assoc,
          R.coverOneParameter_apply p hp, map_mul, Units.val_mul, R.project_coverExp p hp]
      · rfl

include hp in
omit [IsTopologicalGroup E] in
/-- The lifted algebraic scale is continuous. -/
theorem continuous_coverAlgebraicScale : Continuous (coverAlgebraicScale R p) := by
  have h := continuous_projectUnit R p hp
  have hu := R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous
  have hinv := (Units.continuous_val.comp hu.inv).norm
  change Continuous (fun g : E => max 1 (max ‖a g‖ ‖((R.toUnits (p g))⁻¹ : 𝔸ˣ).val‖))
  exact continuous_const.max (h.norm.max hinv)

include hp in
/-- An ambient smooth function whose restricted support lies in a compact
subset of the open defining region gives a Schwartz function on the cover. -/
theorem coverLocalTest_mem_schwartz [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {U C : Set E} {f : 𝔸 → ℂ} (hU : IsOpen U)
    (hC : IsCompact C) (hCU : C ⊆ U) (hs : U ∩ a ⁻¹' tsupport f ⊆ C)
    (hf : ContDiff ℝ ∞ f) : R.coverLocalTest p U f ∈ CoverSchwartzSpace R p μ := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let F := ambientMixedDerivative R f
  let D w := R.coverLocalTest p U (F w)
  have hF (w) : ContDiff ℝ ∞ (F w) := contDiff_ambientMixedDerivative R hf w
  have hsF (w) : U ∩ a ⁻¹' tsupport (F w) ⊆ C :=
    fun _ hx => hs ⟨hx.1, tsupport_ambientMixedDerivative_subset R f w hx.2⟩
  have hcD (w) : Continuous (D w) :=
    R.continuous_coverLocalTest p hp hU hC.isClosed hCU (hsF w) (hF w).continuous
  refine ⟨fun w xy => D w (xy.1⁻¹ * xy.2), rfl,
    fun w => (hcD w).comp (continuous_fst.inv.mul continuous_snd), ?_, ?_⟩
  · intro i w xy
    let c := coverOrbitCurve R p i xy
    let x := xy.1⁻¹ * xy.2
    have h0 : c 0 = x := coverOrbitCurve_zero R p i xy
    have hc : ContinuousAt c 0 := (continuous_coverOrbitCurve R p hp i xy).continuousAt
    change HasDerivAt (fun t => D w (c t)) (D (i :: w) x) 0
    by_cases hx : x ∈ U
    · have hU' : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := hc (by rw [h0]; exact hU.mem_nhds hx)
      have h := ((hF w).differentiable (by simp) (a x)).hasFDerivAt
      have h' := hasDerivAt_project_coverOrbitCurve R p hp i xy
      have h'' : HasDerivAt (fun t => F w (a (c t))) (F (i :: w) (a x)) 0 := by
        have h_at : HasFDerivAt (F w) (fderiv ℝ (F w) (a x)) (a (c 0)) := by rwa [h0]
        exact h_at.comp_hasDerivAt 0 h'
      change HasDerivAt (fun t => D w (c t)) (U.indicator (F (i :: w) ∘ a) x) 0
      rw [indicator_of_mem hx]
      exact h''.congr_of_eventuallyEq (hU'.mono fun _ ht => indicator_of_mem ht _)
    · have hxC : x ∉ C := fun h => hx (hCU h)
      have hC' : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∉ C :=
        hc (by rw [h0]; exact hC.isClosed.isOpen_compl.mem_nhds hxC)
      rw [show D (i :: w) x = 0 from coverLocalTest_eq_zero_off R p (hsF _) hxC]
      exact (hasDerivAt_const _ _).congr_of_eventuallyEq
        (hC'.mono fun _ ht => coverLocalTest_eq_zero_off R p (hsF w) ht)
  · intro w m
    have hDcompact : HasCompactSupport (D w) := hC.of_isClosed_subset isClosed_closure
      (R.tsupport_coverLocalTest_subset p hC.isClosed (hsF w))
    have hscale : Continuous (fun g => (coverAlgebraicScale R p g : ℂ) ^ m) :=
      (Complex.continuous_ofReal.comp (R.continuous_coverAlgebraicScale p hp)).pow m
    have hi := (hscale.mul (hcD w)).integrable_of_hasCompactSupport hDcompact.mul_left (μ := μ)
    apply memLp_one_iff_integrable.mpr
    change Integrable (fun g => (coverAlgebraicScale R p g : ℂ) ^ m * D w (1⁻¹ * g)) μ
    simp only [inv_one, one_mul]
    exact hi

end Langlands.RealReductive.RealReductiveGroup
