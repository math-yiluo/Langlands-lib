import Langlands.Covering.CentralCoverHarishChandraComponents
import Langlands.Covering.CentralCoverStandardShiftIntegral
import Langlands.Global.AdelicLocalFinitenessComponentShifts

/-! # Translated weighted components on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel HarishChandraDecomposition
  ConstantTermComposition LeftCosetSpace Langlands.Analysis.InvariantTranslation

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "V[" J "]" => adelicPoints F G (standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J))
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "D̃" => π ⁻¹' fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
local notation "μ" => coverHaarMeasure hπ
local notation "mW[" W "]" => coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W

include hσ in
private theorem lintegral_enorm_sq_mul_left_le (J : Idx) (b : E)
    (hb : 𝓕.IsLeviNormalizingPoint J.1 (π b))
    {f : E → ℂ} (hf : Measurable f) (hfΛ : IsLeftInvariantUnder Λ f)
    (hfU : IsLeftInvariantUnder (j.lift J).range f)
    {W : A → ℝ≥0∞} (hW : Measurable W)
    (hWΛ : ∀ l ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν, ∀ x, W (l * x) = W x)
    (hWU : ∀ w : V[J], ∀ x, W (w.val * x) = W x)
    {κ : ℝ≥0∞} (hκ : ∀ x, W x ≤ κ * W (π b * x)) :
    haveI : LocallyCompactSpace V[J] :=
      (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
    ∫⁻ x in D̃, ‖f (b * x)‖ₑ ^ 2 * W (π x) ∂μ ≤
      κ * (mulEquivHaarChar (conjPoints F G (π b) hb.2.1 hb.2.2) : ℝ≥0∞) *
        ∫⁻ x in D̃, ‖f x‖ₑ ^ 2 * W (π x) ∂μ := by
  let : LocallyCompactSpace V[J] :=
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
  let g : E → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ 2 * W (π x)
  have hg : Measurable g := (hf.enorm.pow_const 2).mul
    (hW.comp hπ.isCoveringMap.continuous.measurable)
  have hgΛ : ∀ l ∈ Λ, ∀ x, g (l * x) = g x := by
    intro l hl x
    have hlπ : π l ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν := by
      obtain ⟨a, rfl⟩ := hl
      rw [show π (parabolicRationalLift σ p₀ a) = a.val from
        hσ ⟨a.val, parabolicPrincipalSubgroup_le F p₀ a.property⟩]
      rw [← parabolicPrincipalSubgroup_eq_minimalParabolicImage F 𝓕.i 𝓕.ν]
      exact a.property
    simp only [g, hfΛ l hl x, map_mul, hWΛ (π l) hlπ]
  have hgU : ∀ w : V[J], ∀ x, g (j.lift J w * x) = g x := by
    intro w x
    simp only [g, hfU _ ⟨w, rfl⟩ x, map_mul, (j.isLift J).lift w, hWU w]
  have hs := coverStandardShiftIntegral hπ 𝓕.i 𝓕.ν hσ
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2 (j.lift J) (j.isLift J)
      b hb.1 hb.2.1 hb.2.2 g hg hgΛ hgU
  calc
    _ ≤ ∫⁻ x in D̃, κ * g (b * x) ∂μ := by
      refine lintegral_mono fun x => ?_
      calc
        ‖f (b * x)‖ₑ ^ 2 * W (π x) ≤ ‖f (b * x)‖ₑ ^ 2 * (κ * W (π b * π x)) := by
          gcongr
          exact hκ (π x)
        _ = κ * g (b * x) := by simp only [g, map_mul]; ac_rfl
    _ = κ * ∫⁻ x in D̃, g (b * x) ∂μ :=
      lintegral_const_mul _ (hg.comp (continuous_const.mul continuous_id).measurable)
    _ = _ := by rw [hs, mul_assoc]

/-- Translating a weighted component by a lift of a Levi-centralizing,
radical-normalizing point gives a bounded operator under a forward weight comparison. -/
def CoverTranslatedComponentStatement : Prop :=
  ∀ (W : A → ℝ≥0∞), Measurable W →
    (∀ l ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν, ∀ x, W (l * x) = W x) →
    (∀ (J : Idx) (w : V[J]) x, W (w.val * x) = W x) →
    ∀ (P : Finset (characterLattice 𝓕.T)) (b : E),
    ∀ (hb : 𝓕.IsLeviNormalizingPoint (𝓕.finsetIndex P).1 (π b)),
    ∀ (κ : ℝ≥0∞), κ ≠ ∞ → (∀ x, W x ≤ κ * W (π b * x)) →
    haveI : LocallyCompactSpace V[𝓕.finsetIndex P] :=
      (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν
        (𝓕.finsetIndex P).1).locallyCompactSpace
    let B := Lp ℂ 2 mW[W]
    ∃ L : B →L[ℂ] B,
      ‖L‖ ≤ ((κ * (mulEquivHaarChar (conjPoints F G (π b) hb.2.1 hb.2.2) : ℝ≥0∞))
        ^ (1 / 2 : ℝ)).toReal * 2 ^ P.card ∧
      ∀ (a : B) (f : E → ℂ), Measurable f → f =ᵐ[mW[W]] a →
        L a =ᵐ[mW[W]] fun x => j.foldedComponent hσ P f (b * x)

set_option maxHeartbeats 800000 in
theorem coverTranslatedComponent : j.CoverTranslatedComponentStatement hπ hσ := by
  intro W hW hWΛ hWU P b hb κ hκtop hκ
  let J := 𝓕.finsetIndex P
  let : LocallyCompactSpace V[J] :=
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
  let c : ℝ≥0∞ := mulEquivHaarChar (conjPoints F G (π b) hb.2.1 hb.2.2)
  have hKtop : κ * c ≠ ∞ := ENNReal.mul_ne_top hκtop ENNReal.coe_ne_top
  let invariant : (E → ℂ) → Prop := fun f =>
    IsLeftInvariantUnder Λ f ∧ IsLeftInvariantUnder (j.lift J).range f
  have hsub : ∀ f g, invariant f → invariant g → invariant (f - g) := fun f g hf hg =>
    ⟨fun l hl x => by simp only [Pi.sub_apply, hf.1 l hl x, hg.1 l hl x],
     fun l hl x => by simp only [Pi.sub_apply, hf.2 l hl x, hg.2 l hl x]⟩
  have hadd : ∀ f g, invariant f → invariant g → invariant (f + g) := fun f g hf hg =>
    ⟨fun l hl x => by simp only [Pi.add_apply, hf.1 l hl x, hg.1 l hl x],
     fun l hl x => by simp only [Pi.add_apply, hf.2 l hl x, hg.2 l hl x]⟩
  have hsmul : ∀ (a : ℂ) f, invariant f → invariant (a • f) := fun a f hf =>
    ⟨fun l hl x => by simp only [Pi.smul_apply, hf.1 l hl x],
     fun l hl x => by simp only [Pi.smul_apply, hf.2 l hl x]⟩
  have hbound : ∀ f : E → ℂ, Measurable f → invariant f →
      ∫⁻ x in D̃, ‖f (b * x)‖ₑ ^ 2 * W (π x) ∂μ ≤
        κ * c * ∫⁻ x in D̃, ‖f x‖ₑ ^ 2 * W (π x) ∂μ :=
    fun f hf hInv => j.lintegral_enorm_sq_mul_left_le hπ hσ J b hb hf hInv.1 hInv.2 hW hWΛ
      (hWU J) hκ
  obtain ⟨T, hTnorm, hTae, hTinv, _⟩ :=
    j.coverWeightedHarishChandraComponents hπ hσ W hW hWΛ hWU
  have hrep : ∀ (a : Lp ℂ 2 mW[W]) (f : E → ℂ), Measurable f → f =ᵐ[mW[W]] a →
      Measurable (j.foldedComponent hσ P f) ∧ invariant (j.foldedComponent hσ P f) ∧
      j.foldedComponent hσ P f =ᵐ[mW[W]] alternatingSum T P a := by
    intro a f hf hfa
    refine ⟨?_, j.foldedComponent_invariant hπ hσ P f (fun S => hTinv S f),
      (alternatingSum_apply_ae T a _ (fun S => hTae S a f hf hfa) P).symm⟩
    unfold foldedComponent alternatingSum
    have hm := Finset.measurable_sum P.powerset
      (f := fun S => ((-1 : ℂ) ^ (P \ S).card) • j.foldedConstantTerm hσ S f)
      fun S _ => (j.measurable_foldedConstantTerm hπ hσ S hf).const_smul _
    convert hm using 1
    funext x
    simp [Finset.sum_apply]
  have hTrep : ∀ a, ∃ f : E → ℂ, Measurable f ∧ invariant f ∧ f =ᵐ[mW[W]] alternatingSum T P a :=
    fun a => by
      have ha := Lp.aestronglyMeasurable a
      exact ⟨_, hrep a _ ha.stronglyMeasurable_mk.measurable ha.ae_eq_mk.symm⟩
  have hWπ := hW.comp hπ.isCoveringMap.continuous.measurable
  refine ⟨translateCLM b invariant (κ * c) hWπ hsub hadd hsmul hKtop hbound
    (alternatingSum T P) hTrep, ?_, ?_⟩
  · refine (norm_translateCLM_le b invariant (κ * c) hWπ hsub hadd hsmul hKtop hbound
      (alternatingSum T P) hTrep).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_alternatingSum_le T hTnorm P) ENNReal.toReal_nonneg
  · intro a f hf hfa
    obtain ⟨hm, hi, he⟩ := hrep a f hf hfa
    exact translateCLM_ae b invariant (κ * c) hWπ hsub hadd hsmul hKtop hbound
      (alternatingSum T P) hTrep a hm hi he

/-- A forward weight comparison bounds translation of the component by each nonnegative power. -/
theorem exists_translatedComponent_pow (W : A → ℝ≥0∞) (hW : Measurable W)
    (hWΛ : ∀ l ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν, ∀ x, W (l * x) = W x)
    (hWU : ∀ (J : Idx) (w : V[J]) x, W (w.val * x) = W x)
    (P : Finset (characterLattice 𝓕.T)) (b : E)
    (hb : 𝓕.IsLeviNormalizingPoint (𝓕.finsetIndex P).1 (π b))
    {κ : ℝ≥0∞} (hκtop : κ ≠ ∞) (hκ : ∀ x, W x ≤ κ * W (π b * x)) :
    ∃ L : ℕ → (Lp ℂ 2 mW[W] →L[ℂ] Lp ℂ 2 mW[W]),
      ∀ q (a : Lp ℂ 2 mW[W]) (f : E → ℂ), Measurable f → f =ᵐ[mW[W]] a →
        L q a =ᵐ[mW[W]] fun x => j.foldedComponent hσ P f (b ^ q * x) := by
  have hop (q : ℕ) := j.coverTranslatedComponent hπ hσ W hW hWΛ hWU P (b ^ q)
    (by simpa only [map_pow] using hb.pow q) (κ ^ q) (ENNReal.pow_ne_top hκtop)
    (by simpa only [map_pow] using weight_le_pow hκ q)
  choose L _ hL using hop
  exact ⟨L, hL⟩

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
