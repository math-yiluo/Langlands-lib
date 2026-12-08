import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances

/-! # Continuous changes of growth exponent and level on a finite cover -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Covering.CentralCover.UniformGrowthFrechetSpace

open Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicEnvelopingAlgebra AdelicDifferentialCommutator)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho)
  {R S : ℝ} {L M : Subgroup E}

local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Growth[" R ", " L "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "ν" => RepresentationGrowth.adelicSourceNorm F G rho
local notation "B" => lp (fun _ : E => ℂ) ∞

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Continuity into the growth space can be tested after every weighted derivative. -/
theorem continuous_of_weightedDerivative {X : Type*} [TopologicalSpace X] (f : X → Growth[R, L])
    (hf : ∀ a : UEA, Continuous (weightedDerivative hsmooth hcalc rho π σ hN hrho R L a ∘ f)) :
    Continuous f := by
  change @Continuous X Growth[R, L] _ (⨅ a : UEA, TopologicalSpace.induced
    (weightedDerivative hsmooth hcalc rho π σ hN hrho R L a) inferInstance) f
  exact continuous_iInf_rng.mpr fun a => continuous_induced_rng.mpr (hf a)

private def weightRatio (hRS : R ≤ S) : B := by
  let k : ℝ := (N : ℝ) ^ (∑ w : NumberField.InfinitePlace F, w.mult)
  have hk : 0 < k := pow_pos (by exact_mod_cast hN) _
  have hν (g : AdelicGroupPoints F G) :
      ν g = k⁻¹ * RepresentationGrowth.adelicHeight F G rho g := by
    rw [RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm F G rho g,
      ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  refine ⟨fun e => (ν (π e) ^ (R - S) : ℝ), memℓp_infty ⟨(k⁻¹) ^ (R - S), ?_⟩⟩
  rintro _ ⟨e, rfl⟩
  have he := RepresentationGrowth.one_le_adelicHeight F G rho hN (π e)
  change ‖((ν (π e) ^ (R - S) : ℝ) : ℂ)‖ ≤ (k⁻¹) ^ (R - S)
  rw [hν, Real.mul_rpow (inv_nonneg.mpr hk.le) (zero_le_one.trans he),
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos he (sub_nonpos.mpr hRS))

private def weaken (hRS : R ≤ S) (hML : M ≤ L) (f : Growth[R, L]) : Growth[S, M] := by
  let f₀ : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L := f
  refine ⟨f₀.val, f₀.property.1, f₀.property.2.1,
    fun l hl => f₀.property.2.2.1 l (hML hl), ?_⟩
  obtain ⟨slices, hslice, hgrowth⟩ := f₀.property.2.2.2
  refine ⟨slices, hslice, fun a => ?_⟩
  obtain ⟨C, hC⟩ := hgrowth a
  let b := weightRatio rho π hN hRS
  have hpos (e : E) := RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 1))
    (Real.rpow_pos_of_pos (hpos 1) R)
  refine ⟨C * ‖b‖, fun e => ?_⟩
  have hb := lp.norm_apply_le_norm ENNReal.top_ne_zero b e
  change ‖((ν (π e) ^ (R - S) : ℝ) : ℂ)‖ ≤ ‖b‖ at hb
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos e) _)] at hb
  calc
    _ ≤ C * ν (π e) ^ R := hC e
    _ = (C * ν (π e) ^ (R - S)) * ν (π e) ^ S := by
      rw [mul_assoc, ← Real.rpow_add (hpos e), sub_add_cancel]
    _ ≤ (C * ‖b‖) * ν (π e) ^ S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC₀)
        (Real.rpow_nonneg (hpos e).le _)

/-- Increasing the exponent and restricting the level gives a continuous linear
inclusion that acts by the identity on the underlying functions. -/
def weakenCLM (hπ : IsCoveringMap π) (hRS : R ≤ S) (hML : M ≤ L) :
    Growth[R, L] →L[ℂ] Growth[S, M] where
  toFun := weaken hsmooth hcalc rho π σ hN hrho hRS hML
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_of_weightedDerivative
    intro a
    let b := weightRatio rho π hN hRS
    convert ((continuous_weightedDerivative hsmooth hcalc rho π σ hN hrho R L a).mul
      (continuous_const (y := b))) using 1
    funext f
    apply Subtype.ext
    funext e
    let g := weaken hsmooth hcalc rho π σ hN hrho hRS hML f
    change weightedDerivative hsmooth hcalc rho π σ hN hrho S M a g e =
      weightedDerivative hsmooth hcalc rho π σ hN hrho R L a f e * b e
    rw [weightedDerivative_apply_of_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho S M hπ a
      g e (h := sliceFamily hsmooth hcalc rho π σ hN hrho R L f e)
      (sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L f e),
      weightedDerivative_apply]
    have he := RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)
    change _ = _ * ((ν (π e) ^ (R - S) : ℝ) : ℂ)
    rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Real.rpow_neg he.le, ← Real.rpow_neg he.le, ← Real.rpow_add he]
    congr 3
    ring

@[simp]
theorem toFun_weakenCLM (hπ : IsCoveringMap π) (hRS : R ≤ S) (hML : M ≤ L) (f : Growth[R, L]) :
    toFun hsmooth hcalc rho π σ hN hrho S M (weakenCLM hsmooth hcalc rho π σ hN hrho hπ hRS hML f) =
      toFun hsmooth hcalc rho π σ hN hrho R L f :=
  rfl

end Langlands.Covering.CentralCover.UniformGrowthFrechetSpace
