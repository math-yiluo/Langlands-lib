import Langlands.Shimura.Unitary.HarrisUnitarySmoothSobolev
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessStatement
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientPeriodization
import Langlands.Geometry.Manifold.SmoothGroupUniformLimit

/-! # Completeness of the smooth functions on a compact quotient of the norm-one group

`harrisUnitarySmoothCompleteness` proves `HarrisUnitarySmoothCompletenessStatement`: a sequence of
smooth functions on `Δ \ G¹` whose derivatives along every word in `𝔤¹` are Cauchy in the
square mean converges, with all these derivatives, to a smooth function. The Sobolev bound
`exists_norm_le_sum_norm_smoothEmbedding` turns square-mean Cauchy sequences into uniformly
Cauchy ones; the uniform limits are smooth with the expected derivatives by
`contMDiff_of_tendstoLocallyUniformly_invariantDerivatives`. See
`HarrisUnitarySmoothCompletenessProof.md`. -/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.Geometry.Manifold Langlands.QuotientIntegration
  Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
local notation "IU" => 𝓘(ℝ, 𝔤₀)

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ

local instance harrisUnitaryCompletenessAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-- The invariant derivative along `Y` of the pull-back of a smooth function `f` to `G¹` is the
pull-back of `π(Y) f`. -/
theorem groupDirectionalValue_harrisUnitaryPullback
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (Y : 𝔤₀) (f : S∞) :
    letI := (hU).chartedSpace
    letI := (hU).lieGroup ∞
    groupDirectionalValue IU Y (fun x => f.val (q x)) =
      fun x => (π (HarrisUnitaryLieAlgebra.mk (Y : M)) f).val (q x) := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  funext x
  let g (u : G¹) := f.val (q (x * u))
  let φ (Y : 𝔤₀) := g (h.expG Y)
  have hg : ContMDiff IU 𝓘(ℝ, ℂ) ∞ g :=
    (contMDiff_harrisUnitarySmoothQuotient_pullback Δ f).comp (contMDiff_const.mul contMDiff_id)
  have hφ : ContDiff ℝ ∞ φ := (hg.comp h.contMDiff_expG).contDiff
  have harg : (chartAt 𝔤₀ (1 : G¹)) 1 = 0 := h.chart_self 1
  have hfun : g ∘ (chartAt 𝔤₀ (1 : G¹)).symm = φ := by
    funext Y
    change g (1 * h.expG Y) = g (h.expG Y)
    rw [one_mul]
  have heq : mvfderiv IU g 1 = fderiv ℝ φ 0 := by
    have hd := ((hg 1).mdifferentiableAt (by simp)).mvfderiv
    simpa [writtenInExtChartAt, harg, hfun, chartAt_self_eq] using hd
  have hd := (hφ.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).smul_const Y) (by simp)
  rw [one_smul] at hd
  have hright :=
    hπ (fun t => harrisUnitaryExp n I d (t • Y)) _ (isHarrisUnitaryTangent_exp Y) f (q x)
  change mvfderiv IU g 1 Y = _
  rw [heq]
  exact hd.unique hright

/-- **Completeness.** If, for every word `w` in `𝔤¹`, the classes `ι(π(w) f k)` form a Cauchy
sequence in `L²`, then there is a smooth `g` with `ι(π(w) f k) → ι(π(w) g)` for every word. -/
theorem exists_tendsto_smoothEmbedding_of_cauchySeq (hn : 0 < n) [DiscreteTopology Δ]
    [CompactSpace Q] {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (f : ℕ → S∞)
    (hf : ∀ w : List 𝔤¹, CauchySeq fun k => L.smoothEmbedding ((w.map π).prod (f k))) :
    ∃ g : S∞, ∀ w : List 𝔤¹,
      Tendsto (fun k => L.smoothEmbedding ((w.map π).prod (f k))) atTop
        (𝓝 (L.smoothEmbedding ((w.map π).prod g))) := by
  classical
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  let T := harrisUnitarySmoothToContinuous Δ
  -- the Sobolev bound, for the derivatives along a word `w`
  obtain ⟨N, word, B, hB, hsob⟩ := exists_norm_le_sum_norm_smoothEmbedding Δ hπ L
  have hsobw : ∀ (w : List 𝔤¹) (u : S∞), ‖T ((w.map π).prod u)‖ ≤
      ∑ j, B j * ‖L.smoothEmbedding (((word j ++ w).map π).prod u)‖ := by
    intro w u
    refine (ContinuousMap.norm_le _
      (Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (norm_nonneg _))).2 fun z => ?_
    refine (hsob ((w.map π).prod u) z).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [List.map_append, List.prod_append, Module.End.mul_apply]
  -- the derivatives along every word are uniformly Cauchy
  have hcauchy : ∀ w : List 𝔤¹, CauchySeq fun k => T ((w.map π).prod (f k)) := by
    intro w
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hsum : Tendsto (fun p : ℕ × ℕ => ∑ j, B j *
        dist (L.smoothEmbedding (((word j ++ w).map π).prod (f p.1)))
          (L.smoothEmbedding (((word j ++ w).map π).prod (f p.2)))) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun j _ =>
        (cauchySeq_iff_tendsto_dist_atTop_0.1 (hf (word j ++ w))).const_mul (B j)
      simpa only [mul_zero, Finset.sum_const_zero] using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hsum
    have hsub : T ((w.map π).prod (f p.1)) - T ((w.map π).prod (f p.2)) =
        T ((w.map π).prod (f p.1 - f p.2)) := by
      rw [map_sub, map_sub]
    rw [dist_eq_norm, hsub]
    refine (hsobw w _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [map_sub, map_sub, dist_eq_norm]
  choose G hG using fun w => cauchySeq_tendsto_of_complete (hcauchy w)
  have hstep : ∀ (Y : 𝔤₀) (w : List 𝔤¹) (u : S∞),
      groupDirectionalValue IU Y (fun x => ((w.map π).prod u).val (q x)) =
        fun x => (((HarrisUnitaryLieAlgebra.mk (Y : M) :: w).map π).prod u).val (q x) := by
    intro Y w u
    rw [groupDirectionalValue_harrisUnitaryPullback Δ hπ Y, List.map_cons, List.prod_cons,
      Module.End.mul_apply]
  -- the limits are smooth, with the limits along longer words as derivatives
  obtain ⟨hsmooth, hderiv⟩ := contMDiff_of_tendstoLocallyUniformly_invariantDerivatives
    (E := 𝔤₀) (G := G¹) (l := atTop)
    (f := fun k (w : List 𝔤¹) (x : G¹) => ((w.map π).prod (f k)).val (q x))
    (g := fun w x => G w (q x))
    (fun (Y : 𝔤₀) w => HarrisUnitaryLieAlgebra.mk (Y : M) :: w)
    (fun k w => contMDiff_harrisUnitarySmoothQuotient_pullback Δ _)
    (fun k w Y => hstep Y w (f k))
    (fun w => ((ContinuousMap.tendsto_iff_tendstoUniformly.1 (hG w)).comp q).tendstoLocallyUniformly)
  let gs : List 𝔤¹ → S∞ := fun w =>
    ⟨G w, (mem_harrisUnitarySmoothQuotient_iff Δ (G w)).2 (hsmooth w)⟩
  -- the limits depend linearly on the first letter
  have hGadd : ∀ X X' w, G ((X + X') :: w) = G (X :: w) + G (X' :: w) := by
    intro X X' w
    refine tendsto_nhds_unique (hG ((X + X') :: w)) (((hG (X :: w)).add (hG (X' :: w))).congr
      fun k => ?_)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, map_add,
      LinearMap.add_apply]
  have hGsmul : ∀ (c : ℂ) X w, G ((c • X) :: w) = c • G (X :: w) := by
    intro c X w
    refine tendsto_nhds_unique (hG ((c • X) :: w)) (((hG (X :: w)).const_smul c).congr
      fun k => ?_)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, map_smul,
      LinearMap.smul_apply]
  -- `π(X)` acts on the limits by prepending `X`
  have hreal : ∀ (Y : 𝔤₀) w, π (HarrisUnitaryLieAlgebra.mk (Y : M)) (gs w) =
      gs (HarrisUnitaryLieAlgebra.mk (Y : M) :: w) := by
    intro Y w
    apply Subtype.ext
    funext z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    have h1 := congrFun (groupDirectionalValue_harrisUnitaryPullback Δ hπ Y (gs w)) x
    have h2 := congrFun (hderiv w Y) x
    exact h1.symm.trans h2
  have hall : ∀ X : 𝔤¹, ∀ w, π X (gs w) = gs (X :: w) := by
    intro X
    refine harrisUnitaryRealForm_induction (d := d)
      (p := fun X => ∀ w, π X (gs w) = gs (X :: w)) hn ?_ ?_ ?_ ?_ X
    · intro X hX w
      exact hreal ⟨X.matrices, harrisUnitaryRealForm_mem_lieModel hX⟩ w
    · intro w
      apply Subtype.ext
      have h0 := hGsmul 0 0 w
      rw [zero_smul, zero_smul] at h0
      change (π 0 (gs w)).val = ⇑(G (0 :: w))
      rw [h0, map_zero, LinearMap.zero_apply]
      rfl
    · intro X X' hX hX' w
      rw [map_add, LinearMap.add_apply, hX w, hX' w]
      apply Subtype.ext
      change ⇑(G (X :: w)) + ⇑(G (X' :: w)) = ⇑(G ((X + X') :: w))
      rw [hGadd]
      rfl
    · intro c X hX w
      rw [map_smul, LinearMap.smul_apply, hX w]
      apply Subtype.ext
      change c • ⇑(G (X :: w)) = ⇑(G ((c • X) :: w))
      rw [hGsmul]
      rfl
  have hword : ∀ w : List 𝔤¹, (w.map π).prod (gs []) = gs w := by
    intro w
    induction w with
    | nil => rfl
    | cons X w ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, hall X w]
  -- the square-mean convergence follows from the uniform convergence
  obtain ⟨cst, hcst⟩ : ∃ cst : ℝ, ∀ (u : S∞) (C : ℝ), 0 ≤ C → (∀ z, ‖u.val z‖ ≤ C) →
      ‖L.smoothEmbedding u‖ ≤ cst * C :=
    ⟨_, fun u C hC hu => L.norm_smoothEmbedding_le u hC hu⟩
  refine ⟨gs [], fun w => ?_⟩
  rw [hword w, tendsto_iff_norm_sub_tendsto_zero]
  have h0 := tendsto_iff_norm_sub_tendsto_zero.1 (hG w)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (by simpa only [mul_zero] using h0.const_mul cst)
  rw [← map_sub]
  refine hcst _ _ (norm_nonneg _) fun z => ?_
  exact ContinuousMap.norm_coe_le_norm (T ((w.map π).prod (f k)) - G w) z

/-- **Completeness of the smooth functions on `Δ \ G¹` in the square means of all
derivatives** (Borel–Wallach, III.7.9 and VII.3.1). -/
theorem harrisUnitarySmoothCompleteness (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    HarrisUnitarySmoothCompletenessStatement n I d := by
  intro hn Δ _ _ π hπ L f hf
  exact exists_tendsto_smoothEmbedding_of_cauchySeq Δ (by omega) hπ L f hf

end Langlands.Shimura
