import Langlands.Covering.CentralCoverHarishChandraDirectionalGrowth
import Langlands.Covering.CentralCoverNegativeMaximalConstantTerms
import Langlands.Covering.CentralCoverSmoothLevelAction

/-! # Derivative bounds after subtracting a standard constant term -/

noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts
open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth
open StandardParabolicFamily WeightedSiegel
open private compact_representedRadicalQuotient leftInvariant_minimal_of_rational
  representedRadical_constantTerm_bound coverEnvelopingValue_congr_fun from
  Langlands.Covering.CentralCoverHarishChandraDirectionalGrowth
open private constantTerm_sub_own from Langlands.Covering.CentralCoverNegativeMaximalConstantTerms

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)

local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "rad[" P "]" => (𝓕.iU P ≫ 𝓕.p P)
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ (Standard.parabolicHom 𝓕.i 𝓕.ν ∅))

/-- The part of a function remaining after averaging along one standard radical. -/
def constantTermRemainder (P : Idx) (f : E → ℂ) : E → ℂ := f - j.constantTerm P f

variable {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))
local notation "height" => adelicHeight F G rho
local notation "UEA" => AdelicEnvelopingAlgebra F G hG

/-- The remainder has zero constant term along the same radical. Its enveloping
operators have the same height exponent as those of the original function. -/
theorem constantTermRemainder_growth (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hN : 0 < N) (P : Idx) {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
    {f : E → ℂ} (hf : IsSmoothFunction π f) (hRat : IsLeftInvariantUnder σ.range f)
    (hfix : IsRightInvariantUnder L f) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ D : UEA, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖coverEnvelopingValue hcalc hf D x‖ ≤
      C * height (π x) ^ R) :
    let g := j.constantTermRemainder P f
    IsLeftInvariantUnder Λ g ∧ IsRightInvariantUnder L g ∧ j.constantTerm P g = 0 ∧
    ∃ hg : IsSmoothFunction π g, ∀ D : UEA, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖coverEnvelopingValue hcalc hg D x‖ ≤ C * height (π x) ^ R := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  intro g
  let l := j.representedRadicalLift P
  have hl := j.isLift_representedRadicalLift P
  have hΛ := leftInvariant_minimal_of_rational (𝓕 := 𝓕) hRat
  have hleft := (j.constantTerm_invariant hπ hσ P hf.1.measurable hΛ).1
  have heq := j.coverSubgroupConstantTerm_representedRadicalLift P f
  obtain ⟨hs,hder,_⟩ := coverConstantTermDifferentiation F G (𝓕.U P) rad[P]
    (compact_representedRadicalQuotient P) E π d hG hcalc hπ l hl.continuous f hf
    (j.representedRadicalLift_rational_invariant P hΛ)
  have hct : IsSmoothFunction π (j.constantTerm P f) := heq ▸ hs
  have hright : IsRightInvariantUnder L (j.constantTerm P f) := by
    rw [← heq]
    intro y hy x
    unfold coverSubgroupConstantTerm
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change f (l (Quotient.out u) * (x * y)) = f (l (Quotient.out u) * x)
      rw [← mul_assoc, hfix y hy]
  let a : coverSmoothLevel π L := ⟨f, hf.1, hf.2.1, hfix⟩
  let b : coverSmoothLevel π L := ⟨j.constantTerm P f, hct.1, hct.2.1, hright⟩
  have hg : IsSmoothFunction π g := isSmoothFunction_of_coverSmoothLevel hL (a - b)
  refine ⟨fun y hy x => congrArg₂ (· - ·) (hΛ y hy x) (hleft y hy x),
    fun y hy x => congrArg₂ (· - ·) (hfix y hy x) (hright y hy x),
    constantTerm_sub_own j hπ hσ P hf.1 hΛ, hg, fun D => ?_⟩
  obtain ⟨C,hC,hval⟩ := hb D
  let v := coverEnvelopingValue hcalc hf D
  have hv : IsLeftInvariantUnder σ.range v := by
    intro y hy x
    have h := coverEnvelopingValue_left_covariant hcalc hπ hf D y 1
      (fun z => by rw [hRat y hy z, one_mul]) x
    simpa only [one_mul] using h
  obtain ⟨B,hB,hbound⟩ := representedRadical_constantTerm_bound j rho R P hN hR
  have hd : coverEnvelopingValue hcalc hct D = coverSubgroupConstantTerm rad[P] l v :=
    (coverEnvelopingValue_congr_fun hG hcalc hct hs heq.symm D).trans (hder D)
  refine ⟨C + B*C, add_nonneg hC (mul_nonneg hB hC), fun x => ?_⟩
  have hx : coverEnvelopingValue hcalc hg D x = v x - coverEnvelopingValue hcalc hct D x := by
    change (coverSmoothLevelEnvelopingAction hπ hG hcalc hL D (a - b)).val x = _
    rw [map_sub]
    rfl
  rw [hx, hd, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hval x) (hbound v hv C hC hval x))

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
