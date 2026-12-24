import Langlands.Endoscopy.EllipticSL2.ComparisonCriterion
import Langlands.Endoscopy.EllipticSL2.ContinuousChi
import Langlands.Endoscopy.EllipticSL2.PadicRegular
import Langlands.Endoscopy.EllipticSL2.RealStability

/-! # Testing the auxiliary character identity at fixed stable orbital integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact
attribute [local instance high] torusTopology

section Criterion

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] {u : Fˣ} (f : SL(2, F) → ℂ)
  (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ) (m : RegularMeasures d u)

/-- For every continuous χ-datum and auxiliary twist ρ, the function ρ itself
transfers precisely for the inverse restriction of χ. -/
def TransfersAuxiliaryCharacters : Prop :=
  ∀ (ρ χ : (Extension d)ˣ →ₜ* ℂˣ) (θ : Torus d →ₜ* ℂˣ) (s : Fˣ),
    IsChi d χ.toMonoidHom →
      (TransfersAuxiliary f v L t ρ.toMonoidHom χ.toMonoidHom θ.toMonoidHom s m
        (auxiliaryLift ρ.toMonoidHom (fun _ => 1)) ↔ θ = continuousInverseRestriction χ)

theorem transfersAuxiliaryCharacters_of_one (hl : LocalClasses d) (hL : L ^ 2 = normWeight d (-1))
    (hg : Transfers f v L t m (fun _ => 1)) : TransfersAuxiliaryCharacters f v L t m := by
  intro ρ χ θ s hχ
  exact (transfersAuxiliary_comparison_iff χ.toMonoidHom θ.toMonoidHom s t ρ.toMonoidHom hl
    f v L m hχ hL hg (fun _ _ => one_ne_zero)).trans (continuousComparison_iff hχ θ)

theorem transfersAuxiliaryCharacters_iff (hl : LocalClasses d) (hL : L ^ 2 = normWeight d (-1))
    (h : ∃ χ : (Extension d)ˣ →ₜ* ℂˣ, IsChi d χ.toMonoidHom) :
    TransfersAuxiliaryCharacters f v L t m ↔ Transfers f v L t m (fun _ => 1) := by
  refine ⟨fun hf => ?_, transfersAuxiliaryCharacters_of_one f v L t m hl hL⟩
  obtain ⟨χ, hχ⟩ := h
  have he := (hf χ χ _ 1 hχ).mpr rfl
  have ht := (continuousComparison_iff hχ _).mpr rfl
  rw [← auxiliaryComparison_lift hl, transfersAuxiliary_iff f v L t _ _ _ _ hl m hχ ht,
    transfersRoot_iff f v L t hl m hL] at he
  exact he

end Criterion

section Real

open RealSheets

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) [dt.IsHaarMeasure] (t : ℝˣ) (f₀ : groupTests)

/-- A single real group test works simultaneously for every continuous character
and every compatible choice of regular orbit measures. -/
theorem exists_realCharacterTransfer_fixed_regular :
    ∃ f, SameRealRegularIntegrals μ f f₀ ∧
      ∀ (u : ℝˣ), u ∉ normSubgroup d → ∀ (m : RegularMeasures d u),
        (∀ z hz, CompatibleOrbits μ dt (m z hz)) →
        TransfersAuxiliaryCharacters f.val AbsoluteValue.abs (realLambda a) t m := by
  let g : torusTests d := ⟨fun _ => 1, HasCompactSupport.of_compactSpace _,
    fun _ => 1, contDiff_const, rfl⟩
  obtain ⟨f,hf,he⟩ := (exists_realTransfer_fixed_regular_iff μ a dt t f₀ g).mpr (fun _ => rfl)
  refine ⟨f,hf,fun _ hu m hm => transfersAuxiliaryCharacters_of_one _ _ _ _ m
    (localStatement.2.1 d).1 ((realLambda_sq a).trans (weight_neg_one d).symm) ?_⟩
  exact (transfers_iff_eq_realTransfer a μ dt t hu hm f g).mpr he.symm

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) (ψ : ι → NontrivialAdditiveCharacter F)
  (t : ι → F.Carrierˣ) [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j))
  (f₀ : SchwartzBruhat (SL(2, F.Carrier)))

set_option maxHeartbeats 1600000

include hd in
/-- The same test can detect the character identity at a finite family of distinct
quadratic extensions while preserving every regular stable integral. -/
theorem exists_padicCharacterTransfer_fixed_regular :
    ∃ f, SameRegularStableIntegrals μ f f₀ ∧
      ∀ (i : ι) (u : F.Carrierˣ), u ∉ normSubgroup (d i) → ∀ (m : RegularMeasures (d i) u),
        (∀ z hz, CompatibleOrbits μ (dt i) (m z hz)) →
        TransfersAuxiliaryCharacters f (residueNormalizedAbsoluteValue F.Carrier)
          (padicLambda (d i) (ψ i)) (t i) m := by
  let g : ∀ i, SchwartzBruhat (Torus (d i)) :=
    fun _ => ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  obtain ⟨f,hf,he⟩ :=
    (exists_padicTransfers_fixed_regular_iff μ d dt ψ t hd f₀ g).mpr (fun _ _ => rfl)
  exact ⟨f,hf,fun i u hu m hm => transfersAuxiliaryCharacters_of_one _ _ _ _ m
    (localStatement.1 F.Carrier (d i)).1 (padicLambda_sq (d i) (ψ i)) (he i u hu m hm).1⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
