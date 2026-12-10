import Langlands.Representation.RealReductive.Schwartz
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # Compactly supported smooth functions on the norm-one group -/

noncomputable section

open Filter Set
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

theorem zeroGroupExp_eq_exp_zeroReductive (hI : R.IsInnerType) (X : R.zeroGroupLieAlgebra) :
    R.zeroGroupExp X = (R.zeroReductive hI).exp X :=
  rfl

section Normed

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable (hI : R.IsInnerType)

local notation "S" => R.zeroReductive hI
local notation "I" => 𝓘(ℝ, RealReductiveGroup.lieAlgebra (R.zeroReductive hI))
local instance : ChartedSpace (S).lieAlgebra R.zeroGroup := (S).expChartedSpace
local instance : LieGroup I ∞ R.zeroGroup := (S).lieGroup ∞

theorem isSmoothOnZeroGroup_of_contMDiff {f : R.zeroGroup → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) : R.IsSmoothOnZeroGroup f := by
  intro g
  exact ((S).contMDiffAt_iff_contDiffAt_mul_exp.mp (hf g))

private theorem contMDiff_sliceExp : ContMDiff I I ∞ (S).exp := by
  let := (S).rangeChartedSpace
  exact ((S).contMDiff_rangeEquiv_and_symm ∞).2.comp (S).isExpLieAlgebra.contMDiff_expG

private theorem smooth_and_support_curveDerivative {f : R.zeroGroup → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    {q : R.zeroGroup × ℝ → R.zeroGroup} (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q)
    (hq0 : ∀ g, q (g, 0) = g) :
    let F : R.zeroGroup → ℂ := fun g => deriv (fun t => f (q (g, t))) 0
    ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ tsupport F ⊆ tsupport f := by
  dsimp only
  constructor
  · intro g
    rw [(S).contMDiffAt_iff_contDiffAt_mul_exp]
    let F (Y : (S).lieAlgebra) (t : ℝ) : ℂ := f (q (g * (S).exp Y, t))
    have hfirst : ContMDiff 𝓘(ℝ, (S).lieAlgebra × ℝ) I ∞
        (fun p : (S).lieAlgebra × ℝ => g * (S).exp p.1) :=
      contMDiff_const.mul ((R.contMDiff_sliceExp hI).comp contDiff_fst.contMDiff)
    have hsecond : ContMDiff 𝓘(ℝ, (S).lieAlgebra × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd :=
      contDiff_snd.contMDiff
    have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
      (hf.comp (hq.comp (hfirst.prodMk hsecond))).contDiff
    have hderiv := hF.fderiv_apply (contDiff_const (c := (0 : ℝ)))
      (contDiff_const (c := (1 : ℝ))) (m := ∞) (n := ∞) (by simp)
    simpa only [F, fderiv_apply_one_eq_deriv] using
      hderiv.contDiffAt (x := (0 : (S).lieAlgebra))
  · apply closure_minimal _ (isClosed_tsupport f)
    intro g hg
    by_contra hgf
    have hqg : Continuous (fun t => q (g, t)) := hq.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hnhds : (tsupport f)ᶜ ∈ 𝓝 g := (isClosed_tsupport f).isOpen_compl.mem_nhds hgf
    have ht : ∀ᶠ t in 𝓝 0, q (g, t) ∈ (tsupport f)ᶜ := by
      apply hqg.continuousAt.preimage_mem_nhds
      rwa [hq0]
    have he : (fun t => f (q (g, t))) =ᶠ[𝓝 0] fun _ => 0 :=
      ht.mono fun t ht' => image_eq_zero_of_notMem_tsupport ht'
    exact hg (he.deriv_eq.trans (deriv_const 0 0))

set_option maxHeartbeats 600000 in
private theorem smooth_and_compact_mixedInvariantDerivative {f : R.zeroGroup → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hcomp : HasCompactSupport f)
    (left right : List R.zeroGroupLieAlgebra) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (R.mixedInvariantDerivative left right f) ∧
      HasCompactSupport (R.mixedInvariantDerivative left right f) := by
  have hexp (X : R.zeroGroupLieAlgebra) :
      ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun p : R.zeroGroup × ℝ => (S).exp (p.2 • (X : (S).lieAlgebra))) := by
    have hX : ContDiff ℝ ∞ (fun t : ℝ => t • (X : (S).lieAlgebra)) :=
      contDiff_id.smul contDiff_const
    exact ((R.contMDiff_sliceExp hI).comp hX.contMDiff).comp contMDiff_snd
  have hexp_zero (X : R.zeroGroupLieAlgebra) :
      (S).exp ((0 : ℝ) • (X : (S).lieAlgebra)) = 1 :=
    (congrArg (S).exp (zero_smul ℝ (X : (S).lieAlgebra))).trans (S).exp_zero
  have hleft (X : R.zeroGroupLieAlgebra) {F : R.zeroGroup → ℂ}
      (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ HasCompactSupport F) :
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (R.leftInvariantDerivative X F) ∧
        HasCompactSupport (R.leftInvariantDerivative X F) := by
    obtain ⟨hs, hc⟩ := R.smooth_and_support_curveDerivative hI hF.1
      (contMDiff_fst.mul (hexp X)) (fun g => by
        change g * (S).exp ((0 : ℝ) • (X : (S).lieAlgebra)) = g
        exact (congrArg (g * ·) (hexp_zero X)).trans (mul_one g))
    exact ⟨hs, hF.2.of_isClosed_subset (isClosed_tsupport _) hc⟩
  have hright (X : R.zeroGroupLieAlgebra) {F : R.zeroGroup → ℂ}
      (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ HasCompactSupport F) :
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (R.rightInvariantDerivative X F) ∧
        HasCompactSupport (R.rightInvariantDerivative X F) := by
    obtain ⟨hs, hc⟩ := R.smooth_and_support_curveDerivative hI hF.1
      ((hexp X).mul contMDiff_fst) (fun g => by
        change (S).exp ((0 : ℝ) • (X : (S).lieAlgebra)) * g = g
        exact (congrArg (· * g) (hexp_zero X)).trans (one_mul g))
    exact ⟨hs, hF.2.of_isClosed_subset (isClosed_tsupport _) hc⟩
  induction left with
  | nil =>
      induction right with
      | nil => exact ⟨hf, hcomp⟩
      | cons X right ih => exact hright X ih
  | cons X left ih => exact hleft X ih

private theorem continuous_cartanLength : Continuous R.cartanLength := by
  obtain ⟨e, he⟩ := (cartanDecomposition 𝔸 G R).1
  let X : G → 𝔸 := fun g => (((e.symm g).2 : R.lieAlgebra) : 𝔸)
  have hX : Continuous X :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous))
  have hdagger : Continuous R.dagger := R.dagger.linear.continuous_of_finiteDimensional
  have htrace : Continuous (fun x : 𝔸 => LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 x)) :=
    ((LinearMap.trace ℝ 𝔸).comp (Algebra.lmul ℝ 𝔸).toLinearMap).continuous_of_finiteDimensional
  refine (Real.continuous_sqrt.comp (htrace.comp ((hdagger.comp hX).mul hX))).congr ?_
  intro g
  have hg := congrFun he (e.symm g)
  rw [e.apply_symm_apply] at hg
  have hl := R.cartanLength_cartanMap (e.symm g).1 (e.symm g).2
  exact ((congrArg R.cartanLength hg).trans hl).symm

end Normed

variable {R}

private theorem nu_lt_top_of_compactSupport {F : R.zeroGroup → ℂ}
    (hF : Continuous F) (hcomp : HasCompactSupport F) (d : R.IwasawaCoordinates)
    {r : ℝ} (hr : 0 ≤ r) :
    HarishChandraSchwartz.nu (fun g : R.zeroGroup => sphericalXi d (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) r F < ⊤ := by
  let W : R.zeroGroup → ℝ :=
    fun g => (sphericalXi d (g : G))⁻¹ * (1 + R.cartanLength (g : G)) ^ r
  have hXi : Continuous (fun g : R.zeroGroup => sphericalXi d (g : G)) :=
    (continuous_sphericalXi d).comp continuous_subtype_val
  have hW : Continuous W :=
    (hXi.inv₀ (fun g => (sphericalXi_pos d (g : G)).ne')).mul
      ((continuous_const.add (R.continuous_cartanLength.comp continuous_subtype_val)).rpow_const
        (fun _ => Or.inr hr))
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image (hF.norm.mul hW).continuousOn
  unfold HarishChandraSchwartz.nu
  refine lt_of_le_of_lt (iSup_le fun g => ?_) (ENNReal.ofReal_lt_top (r := max 0 B))
  rw [← ofReal_norm, HarishChandraSchwartz.weight, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change ‖F g‖ * W g ≤ max 0 B
  by_cases hg : g ∈ tsupport F
  · exact (hB ⟨g, hg, rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero, zero_mul]
    exact le_max_left _ _

/-- Every split-equivariant compact test restricts to a Harish-Chandra Schwartz function
on the norm-one group. -/
theorem schwartzSpace_restrict_testFunction (hI : R.IsInnerType) (d : R.IwasawaCoordinates)
    {χ : R.splitComponent →* ℂˣ} {f : G → ℂ} (hf : f ∈ TestFunction R χ) :
    schwartzSpace d (fun g : R.zeroGroup => f (g : G)) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := (R.zeroReductive hI).expChartedSpace
  have hs := R.contMDiff_restrict hI (f := f) hf.1
  refine ⟨R.isSmoothOnZeroGroup_of_contMDiff hI hs, ?_⟩
  intro left right r hr
  obtain ⟨hF, hcomp⟩ := R.smooth_and_compact_mixedInvariantDerivative hI hs hf.2.1 left right
  exact nu_lt_top_of_compactSupport hF.continuous hcomp d hr

end Langlands.RealReductive.RealReductiveGroup
