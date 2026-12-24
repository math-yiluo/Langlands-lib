import Langlands.Endoscopy.EllipticSL2.CharacterImage
import Langlands.Endoscopy.EllipticSL2.CharacterMatching
import Langlands.Endoscopy.EllipticSL2.ContinuousChi

/-! # Recovering regular orbital matching from character integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

section Criterion

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] {u : Fˣ} (f : SL(2, F) → ℂ)
  (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ) (m : RegularMeasures d u)

/-- Regular orbital matching for a genuine function and an independently given
family of auxiliary functions, for every continuous χ-datum with its matching parameter. -/
def TransfersComparisonFamily (φ : genuineSpace d)
    (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom) : Prop :=
  TransfersRoot f v L t m φ ∧
    ∀ (ρ χ : (Extension d)ˣ →ₜ* ℂˣ) (s : Fˣ), IsChi d χ.toMonoidHom →
      TransfersAuxiliary f v L t ρ.toMonoidHom χ.toMonoidHom
        (continuousInverseRestriction χ).toMonoidHom s m (A ρ)

variable (hl : LocalClasses d) (hL : L ^ 2 = normWeight d (-1))
  {g : Torus d → ℂ} (hg : Continuous g) (ht : Transfers f v L t m g)
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (hs : CharactersSeparate (Torus d))

include hL ht hg hs in
theorem transfersRoot_iff_characterMatch [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)]
    {φ : genuineSpace d} (hφ : Continuous φ.val) :
    TransfersRoot f v L t m φ ↔ GenuineCharacterMatch hl dt φ g := by
  rw [genuineCharacterMatch_iff hl dt hs hφ hg]
  obtain ⟨k, rfl⟩ := (genuineEquiv hl).surjective φ
  rw [transfersRoot_iff _ _ _ _ _ _ hL, (genuineEquiv hl).injective.eq_iff]
  exact ⟨fun hk => eq_of_eqOn_regular ((genuineEquiv_continuous_iff hl k).mp hφ) hg
    (fun z hz => (hk z hz).trans (ht z hz).symm), fun he => he.symm ▸ ht⟩

include hl hL ht hg hs in
theorem transfersAuxiliary_iff_characterMatch
    [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)]
    (ρ : (Extension d)ˣ →ₜ* ℂˣ) (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    {A : auxiliarySpace ρ.toMonoidHom} (hA : Continuous A.val) :
    TransfersAuxiliary f v L t ρ.toMonoidHom χ θ s m A ↔ AuxiliaryCharacterMatch ρ dt A g := by
  rw [auxiliaryCharacterMatch_iff ρ dt hs hA hg]
  obtain ⟨k, rfl⟩ := (auxiliaryLift_bijective ρ.toMonoidHom).2 A
  rw [(auxiliaryLift_bijective ρ.toMonoidHom).1.eq_iff, ← auxiliaryComparison_lift hl,
    transfersAuxiliary_iff _ _ _ _ _ _ _ _ hl m hχ hθ, transfersRoot_iff _ _ _ _ hl m hL]
  have hc := (auxiliaryLift_continuous_iff (ρ := ρ.toMonoidHom) ρ.continuous k).mp hA
  exact ⟨fun hk => eq_of_eqOn_regular hc hg (fun z hz => (hk z hz).trans (ht z hz).symm),
    fun he => he.symm ▸ ht⟩

include hL ht hg hs in
theorem transfersComparisonFamily_iff
    (hχ : ∃ χ : (Extension d)ˣ →ₜ* ℂˣ, IsChi d χ.toMonoidHom)
    {φ : genuineSpace d} {A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom}
    (hφ : Continuous φ.val) (hA : ∀ ρ, Continuous (A ρ).val) :
    TransfersComparisonFamily f v L t m φ A ↔
      HasCharacterIntegrals hl dt φ A (characterIntegral dt g) := by
  constructor
  · rintro ⟨hroot, haux⟩ θ
    refine ⟨fun {_ _} => (transfersRoot_iff_characterMatch f v L t m hl hL hg ht dt hs hφ).mp
      hroot θ, ?_⟩
    intro ρ _ _
    obtain ⟨χ,hc⟩ := hχ
    exact (transfersAuxiliary_iff_characterMatch f v L t m hl hL hg ht dt hs ρ χ.toMonoidHom
      (continuousInverseRestriction χ).toMonoidHom 1 hc ((continuousComparison_iff hc _).mpr rfl)
      (hA ρ)).mp (haux ρ χ 1 hc) θ
  · intro h
    constructor
    · let : MeasurableSpace (rootCover d) := borel _
      have : BorelSpace (rootCover d) := ⟨rfl⟩
      exact (transfersRoot_iff_characterMatch f v L t m hl hL hg ht dt hs hφ).mpr
        (fun θ => (h θ).1)
    · intro ρ χ s hc
      let : MeasurableSpace (auxiliaryQuotient d) := borel _
      have : BorelSpace (auxiliaryQuotient d) := ⟨rfl⟩
      exact (transfersAuxiliary_iff_characterMatch f v L t m hl hL hg ht dt hs ρ χ.toMonoidHom
        (continuousInverseRestriction χ).toMonoidHom s hc ((continuousComparison_iff hc _).mpr rfl)
        (hA ρ)).mpr (fun θ => (h θ).2 ρ)

end Criterion

section Real

open RealSheets

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (a : ℝˣ)
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (t : ℝˣ) {u : ℝˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))

include hu h in
theorem realTransfersComparisonFamily_iff (f : groupTests)
    {φ : genuineSpace d} {A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom}
    (hφ : Continuous φ.val) (hA : ∀ ρ, Continuous (A ρ).val) :
    TransfersComparisonFamily f.val AbsoluteValue.abs (realLambda a) t m φ A ↔
      HasCharacterIntegrals (localStatement.2.1 d).1 dt φ A
        (characterIntegral dt (realTransfer a μ dt t f).val) :=
  transfersComparisonFamily_iff _ _ _ _ _ _ ((realLambda_sq a).trans (weight_neg_one d).symm)
    (test_continuous (coords_continuous d) (realTransfer a μ dt t f))
    ((transfers_iff_eq_realTransfer a μ dt t hu h f _).mpr rfl) dt
    (charactersSeparate_realTorus d) ⟨realChi d,realChi_isChi d⟩ hφ hA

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

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure] {d : F.Carrier} [Fact (¬ IsSquare d)]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
  {u : F.Carrierˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))

set_option maxHeartbeats 1200000 in
include hu h in
theorem padicTransfersComparisonFamily_iff (f : SchwartzBruhat (SL(2, F.Carrier)))
    {φ : genuineSpace d} {A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom}
    (hφ : Continuous φ.val) (hA : ∀ ρ, Continuous (A ρ).val) :
    TransfersComparisonFamily f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ)
        t m φ A ↔ HasCharacterIntegrals (localStatement.1 F.Carrier d).1 dt φ A
          (characterIntegral dt (padicTransfer d ψ μ dt t f)) :=
  transfersComparisonFamily_iff _ _ _ _ _ _ (padicLambda_sq d ψ)
    (padicTransfer d ψ μ dt t f).continuous
    ((transfers_iff_eq_padicTransfer ψ μ dt t hu h f _).mpr rfl) dt
    (charactersSeparate_nonarchimedeanTorus d)
    (exists_continuousChi_of_totallyDisconnected (localStatement.1 F.Carrier d).1) hφ hA

end Padic

end Langlands.Endoscopy.EllipticSL2
