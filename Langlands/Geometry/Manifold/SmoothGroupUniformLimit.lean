import Langlands.Geometry.Manifold.SmoothGroupChartDerivative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Locally uniform limits of invariant derivatives -/

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {ι A : Type*} {l : Filter ι} [l.NeBot]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "J" => Fin (Module.finrank ℝ E)

variable {f : ι → A → G → ℂ} {g : A → G → ℂ}

/-- Assemble a coordinate derivative from scalar values in an invariant frame. -/
def invariantCoordinateDerivative {ι' : Type*} [Fintype ι']
    (L : ι' → E →L[ℝ] ℝ) (d : ι' → ℂ) : E →L[ℝ] ℂ :=
  ∑ j, (L j).smulRight (d j)

private theorem exists_chartDerivativeLimits
    {U : Set G} (hU : IsOpen U)
    (step : GroupLieAlgebra 𝓘E G → A → A)
    (hs : ∀ i a, ContMDiffOn 𝓘E 𝓘(ℝ, ℂ) ∞ (f i a) U)
    (hder : ∀ i a X, EqOn (groupDirectionalValue 𝓘E X (f i a)) (f i (step X a)) U)
    (hlim : ∀ a, TendstoLocallyUniformlyOn (fun i => f i a) (g a) l U)
    (ψ : E → G) {S : Set E} (hS : IsOpen S)
    (hψ : ContMDiffOn 𝓘E 𝓘E ∞ ψ S) (hψU : MapsTo ψ S U) :
    ∃ (X : J → GroupLieAlgebra 𝓘E G) (L : J → E → E →L[ℝ] ℝ),
      (∀ j, ContDiffOn ℝ ∞ (L j) S) ∧
      ∀ a : A,
        let D : E → E →L[ℝ] ℂ := fun x =>
          invariantCoordinateDerivative (fun j => L j x) (fun j => g (step (X j) a) (ψ x))
        TendstoLocallyUniformlyOn (fun i => fderiv ℝ (f i a ∘ ψ)) D l S ∧
          ∀ x ∈ S, HasFDerivAt (g a ∘ ψ) (D x) x := by
  obtain ⟨X, L, hL, hexp⟩ := exists_invariantDerivativeExpansion_at ψ hS hψ
  refine ⟨X, L, hL, fun a => ?_⟩
  let D (x : E) : E →L[ℝ] ℂ :=
    invariantCoordinateDerivative (fun j => L j x) (fun j => g (step (X j) a) (ψ x))
  let DF (i : ι) (x : E) : E →L[ℝ] ℂ :=
    invariantCoordinateDerivative (fun j => L j x) (fun j => f i (step (X j) a) (ψ x))
  have hF (i : ι) (x : E) (hx : x ∈ S) : HasFDerivAt (f i a ∘ ψ) (DF i x) x := by
    have hfx := (hs i a _ (hψU hx)).contMDiffAt (hU.mem_nhds (hψU hx))
    simpa only [DF, invariantCoordinateDerivative, fun j => hder i a (X j) (hψU hx)]
      using hexp (f i a) x hx hfx
  have hc (a₀ : A) : TendstoLocallyUniformlyOn (fun i => f i a₀ ∘ ψ) (g a₀ ∘ ψ) l S :=
    (hlim a₀).comp ψ hψU hψ.continuousOn
  have hDF : TendstoLocallyUniformlyOn DF D l S := by
    rw [tendstoLocallyUniformlyOn_iff_filter]
    intro x hx
    rw [tendstoUniformlyOnFilter_iff_tendsto, uniformity_eq_comap_neg_add_nhds_zero,
      tendsto_comap_iff]
    let t := l ×ˢ 𝓝[S] x
    have hfc (j : J) : Tendsto (fun p : ι × E =>
        -g (step (X j) a) (ψ p.2) + f p.1 (step (X j) a) (ψ p.2)) t (𝓝 0) := by
      have hp := tendstoLocallyUniformlyOn_iff_filter.mp (hc (step (X j) a)) x hx
      rwa [tendstoUniformlyOnFilter_iff_tendsto, uniformity_eq_comap_neg_add_nhds_zero,
        tendsto_comap_iff] at hp
    have hLC (j : J) : Tendsto (fun p : ι × E => L j p.2) t (𝓝 (L j x)) :=
      (show Tendsto (L j) (𝓝[S] x) (𝓝 (L j x)) from (hL j).continuousOn x hx).comp tendsto_snd
    have hsmul (c : E →L[ℝ] ℝ) (v : ℂ) :
        ContinuousLinearMap.smulRightL ℝ E ℂ c v = c.smulRight v := rfl
    have hSum : Tendsto (fun p : ι × E => ∑ j, (L j p.2).smulRight
        (-g (step (X j) a) (ψ p.2) + f p.1 (step (X j) a) (ψ p.2))) t (𝓝 0) := by
      have hj (j : J) :=
        ((ContinuousLinearMap.smulRightL ℝ E ℂ).isBoundedBilinearMap.continuous.tendsto
          (L j x, 0)).comp ((hLC j).prodMk_nhds (hfc j))
      simpa only [Function.comp_def, hsmul, ContinuousLinearMap.smulRight_zero,
        Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hj j)
    simpa only [Function.comp_def, DF, D, invariantCoordinateDerivative, ← hsmul,
      map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] using hSum
  refine ⟨?_, fun x hx =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn hS hDF hF
      (fun y hy => (hc a).tendsto_at hy) hx⟩
  exact hDF.congr (fun i x hx => (hF i x hx).fderiv.symm)

/-- On an open set, locally uniform convergence of smooth functions and all
their invariant derivatives gives smooth limits and termwise differentiation. -/
theorem contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives
    {U : Set G} (hU : IsOpen U)
    (step : GroupLieAlgebra 𝓘E G → A → A)
    (hs : ∀ i a, ContMDiffOn 𝓘E 𝓘(ℝ, ℂ) ∞ (f i a) U)
    (hder : ∀ i a X, EqOn (groupDirectionalValue 𝓘E X (f i a)) (f i (step X a)) U)
    (hlim : ∀ a, TendstoLocallyUniformlyOn (fun i => f i a) (g a) l U) :
    (∀ a, ContMDiffOn 𝓘E 𝓘(ℝ, ℂ) ∞ (g a) U) ∧
      ∀ a X, EqOn (groupDirectionalValue 𝓘E X (g a)) (g (step X a)) U := by
  have hCD (n : ℕ) {S : Set E} (hS : IsOpen S) (ψ : E → G)
      (hψ : ContMDiffOn 𝓘E 𝓘E ∞ ψ S) (hψU : MapsTo ψ S U) :
      ∀ a, ContDiffOn ℝ n (g a ∘ ψ) S := by
    induction n with
    | zero =>
      intro a
      rw [Nat.cast_zero, contDiffOn_zero]
      refine ((hlim a).comp ψ hψU hψ.continuousOn).continuousOn ?_
      exact Frequently.of_forall fun i => (hs i a).continuousOn.comp hψ.continuousOn hψU
    | succ n ih =>
      intro a
      obtain ⟨X, L, hL, hD⟩ := exists_chartDerivativeLimits hU step hs hder hlim ψ hS hψ hψU
      let D (x : E) : E →L[ℝ] ℂ := ∑ j, (L j x).smulRight (g (step (X j) a) (ψ x))
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
      refine ⟨fun h => ((show (n : ℕ∞ω) ≠ ω by simp) h).elim, D, ?_, fun x hx =>
        ((hD a).2 x hx).hasFDerivWithinAt⟩
      apply ContDiffOn.sum
      intro j _
      exact ((hL j).of_le (by simp)).smulRight (ih (step (X j) a))
  have hg (a : A) : ContMDiffOn 𝓘E 𝓘(ℝ, ℂ) ∞ (g a) U := by
    intro x hxU
    apply ContMDiffAt.contMDiffWithinAt
    let e := extChartAt 𝓘E x
    have hx : e x ∈ e.target := e.map_source (mem_extChartAt_source x)
    have hsymm : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
    let S := e.target ∩ e.symm ⁻¹' U
    have hψ : ContMDiffOn 𝓘E 𝓘E ∞ e.symm e.target := contMDiffOn_extChartAt_symm x
    have hS : IsOpen S :=
      hψ.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target (I := 𝓘E) x) hU
    have hxS : e x ∈ S := ⟨hx, by change e.symm (e x) ∈ U; rwa [hsymm]⟩
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
      contMDiffAt_iff_contDiffAt]
    exact (contDiffOn_infty.mpr (fun n => hCD n hS e.symm
      (hψ.mono Set.inter_subset_left) Set.inter_subset_right a) (e x) hxS).contDiffAt (hS.mem_nhds hxS)
  refine ⟨hg, fun a X => ?_⟩
  intro x hx
  let e := extChartAt 𝓘E (1 : G)
  let ψ (y : E) := x * e.symm y
  let S := e.target ∩ ψ ⁻¹' U
  have hopen : IsOpen e.target := isOpen_extChartAt_target (I := 𝓘E) (1 : G)
  have heT : e 1 ∈ e.target := e.map_source (mem_extChartAt_source (1 : G))
  have he₁ : e.symm (e 1) = 1 := e.left_inv (mem_extChartAt_source (1 : G))
  have hψe : ψ (e 1) = x := by rw [show ψ (e 1) = x * e.symm (e 1) from rfl, he₁, mul_one]
  have hψ : ContMDiffOn 𝓘E 𝓘E ∞ ψ e.target :=
    contMDiffOn_const.mul (contMDiffOn_extChartAt_symm (1 : G))
  have hS : IsOpen S := hψ.continuousOn.isOpen_inter_preimage hopen hU
  have he : e 1 ∈ S := ⟨heT, by change ψ (e 1) ∈ U; rwa [hψe]⟩
  obtain ⟨Y, L, _hL, hD⟩ :=
    exists_chartDerivativeLimits hU step hs hder hlim ψ hS (hψ.mono Set.inter_subset_left)
      Set.inter_subset_right
  have htrans (u : G → ℂ) (hu : ContMDiffAt 𝓘E 𝓘(ℝ, ℂ) ∞ u x) :
      fderiv ℝ (u ∘ ψ) (e 1) X = groupDirectionalValue 𝓘E X u x := by
    let v (y : G) := u (x * y)
    have hv : ContMDiffAt 𝓘E 𝓘(ℝ, ℂ) ∞ v 1 :=
      hu.comp_of_eq ((contMDiff_const.mul contMDiff_id).contMDiffAt) (by simp)
    have hMD : MDifferentiableAt 𝓘E 𝓘E (e.symm : E → G) (e 1) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘E) (n := ∞) (1 : G) (e 1) heT).contMDiffAt
        (hopen.mem_nhds heT)).mdifferentiableAt (by simp)
    change fderiv ℝ (v ∘ e.symm) (e 1) X = mvfderiv 𝓘E v 1 X
    have hc := mvfderiv_comp_apply_of_eq (I := 𝓘E) (I' := 𝓘E) (e 1)
      (hv.mdifferentiableAt (by simp)) hMD he₁ (X : TangentSpace 𝓘E (e 1))
    have hide := mfderivWithin_range_extChartAt_symm (I := 𝓘E) (x := (1 : G))
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hide
    have hide' : mfderiv 𝓘E 𝓘E (e.symm : E → G) (e 1) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘E (e 1)) := hide
    rw [hide'] at hc
    change mvfderiv 𝓘E (v ∘ e.symm) (e 1) X = mvfderiv 𝓘E v 1 X at hc
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hc
    exact hc
  have hfAt (i : ι) : fderiv ℝ (f i a ∘ ψ) (e 1) X = f i (step X a) x :=
    (htrans (f i a) ((hs i a x hx).contMDiffAt (hU.mem_nhds hx))).trans (hder i a X hx)
  have ht := (hD a).1.tendsto_at he
  have htX := ((ContinuousLinearMap.apply (E' := E) ℝ ℂ X).continuous.tendsto _).comp ht
  have hDx := ((hD a).2 (e 1) he).fderiv
  have htarget : (∑ j, (L j (e 1)).smulRight (g (step (Y j) a) (ψ (e 1)))) (X : E) =
      groupDirectionalValue 𝓘E X (g a) x :=
    (congrArg (fun D : E →L[ℝ] ℂ => D X) hDx.symm).trans
      (htrans (g a) ((hg a x hx).contMDiffAt (hU.mem_nhds hx)))
  change Tendsto (fun i => fderiv ℝ (f i a ∘ ψ) (e 1) X) l
    (𝓝 ((∑ j, (L j (e 1)).smulRight (g (step (Y j) a) (ψ (e 1)))) X)) at htX
  rw [funext hfAt, htarget] at htX
  exact tendsto_nhds_unique htX ((hlim (step X a)).tendsto_at hx)

/-- A locally uniform limit of smooth functions and all their invariant
derivatives is smooth, and the limiting derivatives are its actual derivatives.
The index transition records which member differentiates a given member. -/
theorem contMDiff_of_tendstoLocallyUniformly_invariantDerivatives
    (step : GroupLieAlgebra 𝓘E G → A → A)
    (hs : ∀ i a, ContMDiff 𝓘E 𝓘(ℝ, ℂ) ∞ (f i a))
    (hder : ∀ i a X, groupDirectionalValue 𝓘E X (f i a) = f i (step X a))
    (hlim : ∀ a, TendstoLocallyUniformly (fun i => f i a) (g a) l) :
    (∀ a, ContMDiff 𝓘E 𝓘(ℝ, ℂ) ∞ (g a)) ∧
      ∀ a X, groupDirectionalValue 𝓘E X (g a) = g (step X a) := by
  obtain ⟨hg, h⟩ := contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives
    isOpen_univ step (fun i a => (hs i a).contMDiffOn)
    (fun i a X x _ => congrFun (hder i a X) x) (fun a => tendstoLocallyUniformlyOn_univ.mpr (hlim a))
  exact ⟨fun a => contMDiffOn_univ.mp (hg a), fun a X => funext fun x => h a X (mem_univ x)⟩

/-- Local uniform convergence on an open set preserves smoothness and the
invariant differentiation relations among the members of the family. -/
def SmoothGroupLocalUniformLimitStatement (U : Set G)
    (step : GroupLieAlgebra 𝓘E G → A → A)
    (f : ι → A → G → ℂ) (g : A → G → ℂ) (l : Filter ι) : Prop :=
  have := ‹LieGroup 𝓘(ℝ, E) ∞ G›;
  have := ‹FiniteDimensional ℝ E›;
  IsOpen U → l.NeBot →
  (∀ i a, ContMDiffOn 𝓘E 𝓘(ℝ, ℂ) ∞ (f i a) U) →
  (∀ i a X, EqOn (groupDirectionalValue 𝓘E X (f i a)) (f i (step X a)) U) →
  (∀ a, TendstoLocallyUniformlyOn (fun i => f i a) (g a) l U) →
  (∀ a, ContMDiffOn 𝓘E 𝓘(ℝ, ℂ) ∞ (g a) U) ∧
    ∀ a X, EqOn (groupDirectionalValue 𝓘E X (g a)) (g (step X a)) U

omit [l.NeBot] in
theorem smoothGroupLocalUniformLimit (U : Set G)
    (step : GroupLieAlgebra 𝓘E G → A → A) :
    SmoothGroupLocalUniformLimitStatement U step f g l :=
  fun hU hne hs hd hl =>
    letI := hne
    contMDiffOn_of_tendstoLocallyUniformlyOn_invariantDerivatives hU step hs hd hl

theorem smoothGroupLocalUniformLimit_explicit (U : Set G)
    (step : GroupLieAlgebra 𝓘E G → A → A)
    (f : ι → A → G → ℂ) (g : A → G → ℂ) (l : Filter ι) :
    SmoothGroupLocalUniformLimitStatement U step f g l :=
  smoothGroupLocalUniformLimit U step

end Langlands.Geometry.Manifold
