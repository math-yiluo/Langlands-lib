import Langlands.Representation.RealReductive.NilradicalConjugationVanishing
import Langlands.Representation.RealReductive.ParabolicOrbitalVanishingStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound

/-! # The orbital integral in full Levi coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula RealReductiveGroup
open Langlands.LinearLieGroup Filter
open scoped ENNReal Langlands.RealReductive ContDiff Manifold

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

private theorem triple_integral_vanish {L N K : Type v} [MeasurableSpace L]
    [MeasurableSpace N] [MeasurableSpace K] {μL : Measure L} {μN : Measure N} {μK : Measure K}
    [SFinite μL] [SFinite μN] [SFinite μK] (F : L × N × K → ℂ)
    (h : ∀ l k, ∫ n, F (l,n,k) ∂μN = 0) : ∫ p, F p ∂(μL.prod (μN.prod μK)) = 0 := by
  by_cases hi : Integrable F (μL.prod (μN.prod μK))
  · rw [integral_prod F hi]
    refine (integral_congr_ae ?_).trans (integral_zero L ℂ)
    filter_upwards [hi.prod_right_ae] with l hl
    rw [integral_prod_symm _ hl]
    simp [h]
  · exact integral_undef hi

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => P.leviGroup.zeroGroup
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact

theorem levi_conj_split (l t : L) (Y : P.splitZeroPart) :
    ((l : P.leviSubgroup) : G)⁻¹ * (((t : P.leviSubgroup) : G) * (P.splitPartExp Y : G)) *
      ((l : P.leviSubgroup) : G) =
      ((((l⁻¹ * t * l : L) : P.leviSubgroup) * P.splitPartExp Y : P.leviSubgroup) : G) := by
  have he : (P.splitPartExp Y : G) * ((l : P.leviSubgroup) : G) =
      ((l : P.leviSubgroup) : G) * (P.splitPartExp Y : G) :=
    congrArg (fun z : P.leviSubgroup => (z : G)) (P.commute_splitPartExp l Y).eq.symm
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, he]

private theorem orbit_in_parabolic_coordinates (l t : L) (Y : P.splitZeroPart) (n : N) (k : K)
    (γ : R.zeroGroup) (hγ : γ = P.leviZeroInclusion t * (P.splitZeroExp Y : R.zeroGroup)) :
    let x := P.leviZeroInclusion l * P.nilradicalCompactMul (n,k)
    ((x⁻¹ * γ * x : R.zeroGroup) : G) = (k : G)⁻¹ * ((n : G)⁻¹ *
      ((((l⁻¹ * t * l : L) : P.leviSubgroup) * P.splitPartExp Y : P.leviSubgroup) : G) * (n : G)) * k := by
  intro x
  rw [← P.levi_conj_split l t Y, hγ]
  simp only [x, Subgroup.coe_mul, Subgroup.coe_inv, coe_nilradicalCompactMul, coe_leviZeroInclusion]
  change _ * (_ * (P.splitPartExp Y : G)) * _ = _
  group

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

set_option maxHeartbeats 600000 in
/-- The quotient formula reduces the orbital integral to nilradical conjugation. -/
theorem parabolicOrbitalVanishing : ParabolicOrbitalVanishingStatement P := by
  intro hXi hI d f hf hb H hH γ t Y hγ hinj μ measures μL _ _ _ μN _ c hq
  let := R.t2Space
  let := R.secondCountableTopology
  let := P.leviGroup.locallyCompactSpace_zeroGroup
  let := P.leviGroup.secondCountableTopology_zeroGroup
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have hc : Continuous f := by
    obtain ⟨V,_,v,rfl,hs,_⟩ := hf
    exact (show ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (v : G → ℂ) from hs v).continuous
  let Z := twistedCentralizer (MonoidHom.id R.zeroGroup) γ
  let q (p : L × N × K) := leftQuotientMap Z (P.leviZeroInclusion p.1 * P.nilradicalCompactMul p.2)
  have hqc : Continuous q := continuous_quot_mk.comp
    ((P.continuous_leviZeroInclusion.comp continuous_fst).mul
      (P.continuous_nilradicalCompactMul.comp continuous_snd))
  let W := twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ (fun g : R.zeroGroup => f g)
  have hW : Continuous W := continuous_twistedOrbitFunction_id γ (hc.comp continuous_subtype_val)
  change (∫ y, W y ∂measures.quotient) = 0
  rw [hq, integral_smul_measure, integral_map hqc.aemeasurable hW.aestronglyMeasurable]
  suffices (∫ p, W (q p) ∂(μL.prod (μN.prod R.maximalCompactHaar))) = 0 by rw [this, smul_zero]
  apply triple_integral_vanish
  intro l k
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.2⟩
  refine (integral_congr_ae ?_).trans
    (P.integral_nilradical_conjugation_eq_zero μN hXi hI hf hb H hH (l⁻¹ * t * l) Y _ rfl
      (hinj l) k₀⁻¹ k₀)
  exact ae_of_all _ fun n => congrArg f (P.orbit_in_parabolic_coordinates l t Y n k γ hγ)

end Langlands.RealReductive.ParabolicPair
