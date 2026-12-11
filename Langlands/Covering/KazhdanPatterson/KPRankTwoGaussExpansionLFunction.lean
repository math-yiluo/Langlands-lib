import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletSeries
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal

/-! # The finite Hecke `L`-function of the Gauss sum series at `1 - n` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Filter _root_.Topology Set
open Langlands.Global Langlands.Global.CompletionPadic
open scoped NNReal

universe u

section Analytic

/-- **Normal form of a meromorphic continuation.** If a meromorphic function on `ℂ` agrees near a
point `z₀` with a function analytic on a preconnected open set containing `z₀`, its normal form
takes the values of that function on the whole set. -/
theorem toMeromorphicNFOn_eq_of_eventuallyEq {L g : ℂ → ℂ} (hL : Meromorphic L) {H : Set ℂ}
    (hHc : IsPreconnected H) (hg : AnalyticOnNhd ℂ g H) {z₀ x : ℂ}
    (hz₀ : z₀ ∈ H) (hx : x ∈ H) (heq : L =ᶠ[𝓝 z₀] g) :
    toMeromorphicNFOn L univ x = g x := by
  have hm : MeromorphicOn (L - g) H := (hL.meromorphicOn).sub hg.meromorphicOn
  have htop : meromorphicOrderAt (L - g) z₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds] with z hz
    simp [hz]
  have htop' := hm.meromorphicOrderAt_eq_top_of_isPreconnected hHc hz₀ hx htop
  rw [meromorphicOrderAt_eq_top_iff] at htop'
  have hev : L =ᶠ[𝓝[≠] x] g := by
    filter_upwards [htop'] with z hz
    simpa [sub_eq_zero] using hz
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hL.meromorphicOn (mem_univ x)]
  have h2 := toMeromorphicNFAt_eventuallyEq_nhds_congr hev
  rw [h2.eq_of_nhds, toMeromorphicNFAt_eq_self.mpr (hg x hx).meromorphicNFAt]

end Analytic

section Value

variable {K : Type u} [Field K] [NumberField K]

/-- **The finite `L`-function in the half-plane of absolute convergence.** If
`‖χ_v(ϖ_v)‖ = N(v)^{-β}` at every finite place, then at every `s` with `1 < β + Re s` the
meromorphic finite `L`-function of `χ` is the inverse of the reciprocal Euler product. -/
theorem kpGaussFiniteHeckeLFunction_eq (χ : HeckeCharacter K) {β : ℝ}
    (hβ : ∀ v : FinitePlace K,
      ‖((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) :
        ℂˣ) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-β))
    {x : ℂ} (hx : 1 < β + x.re) :
    kpGaussFiniteHeckeLFunction χ x = (HeckeEulerProduct.inverseEulerProduct χ x)⁻¹ := by
  obtain ⟨hLm, hprod⟩ := (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose_spec
  set σ₀ := (exists_meromorphic_partialHeckeEulerProduct χ).choose
  set L := (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose
  set H : Set ℂ := {s : ℂ | 1 - β < s.re} with hHdef
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHc : IsPreconnected H := (convex_halfSpace_re_gt (1 - β)).isPreconnected
  have hHmem : ∀ s ∈ H, 1 < β + s.re := fun s hs => by
    simp only [hHdef, mem_ofPred_eq] at hs
    linarith
  have hdiff : DifferentiableOn ℂ (fun s => (HeckeEulerProduct.inverseEulerProduct χ s)⁻¹) H := by
    refine DifferentiableOn.inv ?_ fun s hs =>
      HeckeEulerProduct.inverseEulerProduct_ne_zero hβ (hHmem s hs)
    exact (HeckeEulerProduct.differentiableOn_inverseEulerProduct hβ).mono fun s hs => hHmem s hs
  have hg : AnalyticOnNhd ℂ (fun s => (HeckeEulerProduct.inverseEulerProduct χ s)⁻¹) H :=
    (Complex.analyticOnNhd_iff_differentiableOn hHo).mpr hdiff
  set r : ℝ := max σ₀ (1 - β) with hr
  have hz₀ : ((r + 1 : ℝ) : ℂ) ∈ H := by
    simp only [hHdef, mem_ofPred_eq, Complex.ofReal_re]
    linarith [le_max_right σ₀ (1 - β)]
  have hx' : x ∈ H := by
    simp only [hHdef, mem_ofPred_eq]
    linarith
  have heq : L ∅ =ᶠ[𝓝 ((r + 1 : ℝ) : ℂ)] fun s => (HeckeEulerProduct.inverseEulerProduct χ s)⁻¹ := by
    have hopen : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : ((r + 1 : ℝ) : ℂ) ∈ {s : ℂ | r < s.re} := by
      show r < ((r + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with s hs
    change r < s.re at hs
    have h1 := (hprod ∅ s (lt_of_le_of_lt (le_max_left σ₀ (1 - β)) hs)).1
    have h2 := HeckeEulerProduct.hasProd_lFactor hβ (s := s)
      (by linarith [le_max_right σ₀ (1 - β)])
    have h2' := (Equiv.subtypeUnivEquiv (p := fun v : FinitePlace K => v ∉ (∅ : Finset _))
      (fun v => Finset.notMem_empty v)).hasProd_iff.mpr h2
    exact h1.unique h2'
  unfold kpGaussFiniteHeckeLFunction
  exact toMeromorphicNFOn_eq_of_eventuallyEq (hLm ∅) hHc hg hz₀ hx' heq

end Value

section Shift

variable {K : Type u} [Field K] [NumberField K]

theorem finiteComponent_normPower_apply (s : ℂ) (v : FinitePlace K)
    (u : (FiniteCompletion K v)ˣ) :
    ((HeckeCharacter.normPower K s).finiteComponent v u : ℂ) =
      Complex.exp (s * ((Real.log ‖(u : FiniteCompletion K v)‖ : ℝ) : ℂ)) := by
  change (HeckeCharacter.normPower K s (ideleClassMap K (finiteIdeleInclusion K v u)) : ℂ) = _
  rw [HeckeCharacter.normPower_apply]
  rw [show ((IdeleAbsoluteValue.ideleClass K (ideleClassMap K (finiteIdeleInclusion K v u)) :
    ℝ≥0) : ℝ) = ‖(u : FiniteCompletion K v)‖ from
      IdeleAbsoluteValue.coe_full_finiteIdeleInclusion (F := K) v u]

theorem norm_eq_one_of_discreteValuation (v : FinitePlace K) (u : (FiniteCompletion K v)ˣ)
    (hu : (topologicalData v).discreteValuation (u : FiniteCompletion K v) = 1) :
    ‖(u : FiniteCompletion K v)‖ = 1 := by
  rw [AdelicFunctoriality.FiniteExtension.topologicalData_discreteValuation v] at hu
  rw [NumberField.FinitePlace.norm_def, hu, map_one, NNReal.coe_one]

/-- Twisting by an integral power of the norm shifts the Euler coefficients. -/
theorem coeff_mul_normPower (χ : HeckeCharacter K) (m : ℕ) (v : FinitePlace K) (s : ℂ) :
    HeckeEulerProduct.coeff (χ * HeckeCharacter.normPower K (m : ℂ)) v s =
      HeckeEulerProduct.coeff χ v (s + m) := by
  have hcond : (topologicalData v).multiplicativeConductor
      ((χ * HeckeCharacter.normPower K (m : ℂ)).finiteComponent v) = 0 ↔
      (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0 := by
    refine ((topologicalData v).multiplicativeConductor_eq_zero_iff _).trans
      (Iff.trans ?_ ((topologicalData v).multiplicativeConductor_eq_zero_iff _).symm)
    refine forall_congr' fun u => imp_congr_right fun hu => ?_
    have hN : (HeckeCharacter.normPower K (m : ℂ)).finiteComponent v u = 1 :=
      Units.ext ((finiteComponent_normPower_apply (m : ℂ) v u).trans (by
        rw [norm_eq_one_of_discreteValuation v u hu, Real.log_one, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, Units.val_one]))
    have hmul : (χ * HeckeCharacter.normPower K (m : ℂ)).finiteComponent v u =
        χ.finiteComponent v u * (HeckeCharacter.normPower K (m : ℂ)).finiteComponent v u := rfl
    exact (congrArg (· = (1 : ℂˣ)) (hmul.trans (by rw [hN, mul_one]; rfl))).to_iff
  unfold HeckeEulerProduct.coeff
  by_cases h : (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, HeckeCharacter.finiteComponent_mul,
      ContinuousMonoidHom.mul_apply, Units.val_mul, finiteComponent_normPower_apply,
      HeckeEulerProduct.norm_uniformizerUnit, LocalFactor.PadicAbelian.spectralVariable,
      LocalFactor.PadicAbelian.spectralVariable, HeckeEulerProduct.residueCardinality_eq,
      Real.log_inv, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h]

theorem inverseEulerProduct_mul_normPower (χ : HeckeCharacter K) (m : ℕ) (s : ℂ) :
    HeckeEulerProduct.inverseEulerProduct (χ * HeckeCharacter.normPower K (m : ℂ)) s =
      HeckeEulerProduct.inverseEulerProduct χ (s + m) := by
  unfold HeckeEulerProduct.inverseEulerProduct
  exact tprod_congr fun v => by rw [coeff_mul_normPower]

/-- **The value at `1 - m` of the twisted finite `L`-function.** If `‖χ_v(ϖ_v)‖ = N(v)^{-β}` with
`β > 0`, then `L_f(χ |·|^m, 1 - m)` is the inverse of the reciprocal Euler product of `χ` at `1`. -/
theorem kpGaussFiniteHeckeLFunction_mul_normPower (χ : HeckeCharacter K) {β : ℝ}
    (hβ : ∀ v : FinitePlace K,
      ‖((χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) :
        ℂˣ) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-β))
    (hβ0 : 0 < β) (m : ℕ) :
    kpGaussFiniteHeckeLFunction (χ * HeckeCharacter.normPower K (m : ℂ)) (1 - (m : ℂ)) =
      (HeckeEulerProduct.inverseEulerProduct χ 1)⁻¹ := by
  have hβ' : ∀ v : FinitePlace K,
      ‖(((χ * HeckeCharacter.normPower K (m : ℂ)).finiteComponent v
        (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)) : ℂˣ) : ℂ)‖ =
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(β + m)) := by
    intro v
    have hq : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm v
      exact_mod_cast (zero_lt_one.trans this)
    rw [HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul,
      hβ v, finiteComponent_normPower_apply, HeckeEulerProduct.norm_uniformizerUnit,
      Complex.norm_exp, Real.log_inv]
    rw [show (((m : ℂ) * ((-Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ)).re) =
      -(m : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]; ring]
    rw [neg_add, Real.rpow_add hq, Real.rpow_def_of_pos hq (-(m : ℝ))]
    congr 2
    ring
  rw [kpGaussFiniteHeckeLFunction_eq _ hβ' (x := 1 - (m : ℂ)) (by simp; linarith),
    inverseEulerProduct_mul_normPower, sub_add_cancel]

end Shift

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
