import Langlands.Endoscopy.EllipticSL2.CentralComparison

/-! # Character integrals detecting simultaneous comparison in a central eigenspace -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology


open Cover Cover.EndoscopicSL2

section Characters

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
  (φ : genuineSpace d) (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom)

/-- Character integrals on the section, computed with the given torus measure. -/
def sectionCoefficients : (Torus d →ₜ* ℂˣ) → ℂ :=
  characterIntegral dt (fun z => φ.val (rootSection d z))

/-- Every scalar quotient integral agrees with the corresponding genuine integral. -/
def MatchedCharacterIntegrals : Prop :=
  ∀ (ρ : (Extension d)ˣ →ₜ* ℂˣ) [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)]
    [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)]
    (ξ : GenuineCharacter (coverExtension hl).inl),
      (∫ q, auxiliaryCharacterProduct ρ (A ρ) (characterComparison hl ρ ξ) q
        ∂auxiliaryQuotientMeasure dt) = (∫ p, φ.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl)

variable {φ A}

theorem sectionCoefficients_eq_genuine [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)]
    (hφ : Continuous φ.val) (ξ : GenuineCharacter (coverExtension hl).inl) :
    sectionCoefficients dt φ ((genuineCharacterEquiv hl).symm ξ) =
      ∫ p, φ.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl :=
  (integral_genuineCharacter hl dt φ ξ hφ).symm

variable [dt.IsHaarMeasure] (hs : CharactersSeparate (Torus d))
  (hφ : Continuous φ.val) (hA : ∀ ρ, Continuous (A ρ).val)

include hs hφ hA in
theorem matchedCharacterIntegrals_iff :
    MatchedCharacterIntegrals hl dt φ A ↔
      ∀ ρ, A ρ = auxiliaryComparison ρ.toMonoidHom hl φ := by
  constructor
  · intro h ρ
    let : MeasurableSpace (rootCover d) := borel _
    have : BorelSpace (rootCover d) := ⟨rfl⟩
    let : MeasurableSpace (auxiliaryQuotient d) := borel _
    have : BorelSpace (auxiliaryQuotient d) := ⟨rfl⟩
    exact (integral_characterComparison_iff hl ρ dt hs hφ (hA ρ)).mp (h ρ)
  · intro h ρ _ _ _ _
    exact (integral_characterComparison_iff hl ρ dt hs hφ (hA ρ)).mpr (h ρ)

include hs hφ hA in
theorem regularComparisonData_iff_matchedCharacterIntegrals {g : Torus d → ℂ} (hg : Continuous g) :
    RegularComparisonData φ A g ↔ characterIntegral dt g = sectionCoefficients dt φ ∧
      MatchedCharacterIntegrals hl dt φ A := by
  rw [regularComparisonData_iff_of_continuous hl hφ hA hg,
    matchedCharacterIntegrals_iff hl dt hs hφ hA]
  obtain ⟨k,rfl⟩ := (genuineEquiv hl).surjective φ
  have hc := (genuineEquiv_continuous_iff hl k).mp hφ
  have he : sectionCoefficients dt (genuineEquiv hl k) = characterIntegral dt k :=
    congrArg (characterIntegral dt) ((genuineEquiv hl).symm_apply_apply k)
  rw [he, (genuineEquiv hl).injective.eq_iff]
  simp_rw [auxiliaryComparison_lift]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩
  · rintro ⟨h,h'⟩
    have e := eq_of_characterIntegral_eq dt hs hg hc h
    exact ⟨e.symm, e.symm ▸ h'⟩

end Characters

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)


theorem exists_realComparisonFamily_iff_characterComparison {ε : ℂ} (hε : ε ^ 2 = 1)
    (f₀ : groupTests) (φ : ∀ i, genuineSpace (d i))
    (A : ∀ i, ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom)
    (hφ : ∀ i, Continuous (φ i).val) (hA : ∀ i ρ, Continuous (A i ρ).val) :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧
      ∀ i, AllComparisonTransfers μ (dt i) AbsoluteValue.abs (realLambda (a i)) (t i)
        f.val (φ i) (A i)) ↔ HasStableSign μ ε f₀.val ∧
      RealTransferCoefficients d a t (fun i => sectionCoefficients (dt i) (φ i)) ∧
      (∀ i, CentralSupport ε (sectionCoefficients (dt i) (φ i))) ∧
      ∀ i, MatchedCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i) (φ i) (A i) := by
  have he := exists_realTransfers_characterIntegrals_iff_stableSign μ d dt a t hε f₀
    (fun i => sectionCoefficients (dt i) (φ i))
  simp_rw [realTransfer_hasCharacterIntegrals_iff] at he
  have hi (f : groupTests) (i : ι) :=
    (allComparisonTransfers_real_iff μ (dt i) (a i) (t i) f (φ i) (A i)).trans
      (regularComparisonData_iff_matchedCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i)
        (charactersSeparate_realTorus (d i)) (hφ i) (hA i)
        (test_continuous (coords_continuous _) (realTransfer (a i) μ (dt i) (t i) f)))
  constructor
  · rintro ⟨f,hf,hs,h⟩
    obtain ⟨h₀,hc,hz⟩ := he.mp ⟨f,hf,hs,fun i => ((hi f i).mp (h i)).1⟩
    exact ⟨h₀,hc,hz,fun i => ((hi f i).mp (h i)).2⟩
  · rintro ⟨h₀,hc,hz,hm⟩
    obtain ⟨f,hf,hs,h⟩ := he.mpr ⟨h₀,hc,hz⟩
    exact ⟨f,hf,hs,fun i => (hi f i).mpr ⟨h i,hm i⟩⟩

end Real

section Padic

set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance comparisonCharactersTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance comparisonCharactersValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance comparisonCharactersLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance comparisonCharactersCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance comparisonCharactersProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)


theorem exists_padicComparisonFamily_iff_characterComparison {ε : ℂ} (hε : ε ^ 2 = 1)
    (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (φ : ∀ i, genuineSpace (d i))
    (A : ∀ i, ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom)
    (hφ : ∀ i, Continuous (φ i).val) (hA : ∀ i ρ, Continuous (A i ρ).val) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧
      SameRegularStableIntegrals μ f f₀ ∧ ∀ i, AllComparisonTransfers μ (dt i)
        (residueNormalizedAbsoluteValue F.Carrier) (padicLambda (d i) (ψ i)) (t i) f (φ i) (A i)) ↔
    HasStableSign μ ε f₀ ∧ PadicTransferCoefficients d ψ t (fun i => sectionCoefficients (dt i) (φ i)) ∧
      (∀ i, CentralSupport ε (sectionCoefficients (dt i) (φ i))) ∧
      ∀ i, MatchedCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i) (φ i) (A i) := by
  have he := exists_padicTransfers_characterIntegrals_iff_stableSign μ d dt ψ t hε f₀
    (fun i => sectionCoefficients (dt i) (φ i))
  simp_rw [padicTransfer_hasCharacterIntegrals_iff] at he
  have hi (f : SchwartzBruhat (SL(2, F.Carrier))) (i : ι) :=
    (allComparisonTransfers_padic_iff μ (dt i) (ψ i) (t i) f (φ i) (A i)).trans
      (regularComparisonData_iff_matchedCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i)
        (charactersSeparate_nonarchimedeanTorus (d i)) (hφ i) (hA i)
        (padicTransfer (d i) (ψ i) μ (dt i) (t i) f).continuous)
  constructor
  · rintro ⟨f,hf,hs,h⟩
    obtain ⟨h₀,hc,hz⟩ := he.mp ⟨f,hf,hs,fun i => ((hi f i).mp (h i)).1⟩
    exact ⟨h₀,hc,hz,fun i => ((hi f i).mp (h i)).2⟩
  · rintro ⟨h₀,hc,hz,hm⟩
    obtain ⟨f,hf,hs,h⟩ := he.mpr ⟨h₀,hc,hz⟩
    exact ⟨f,hf,hs,fun i => (hi f i).mpr ⟨h i,hm i⟩⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
