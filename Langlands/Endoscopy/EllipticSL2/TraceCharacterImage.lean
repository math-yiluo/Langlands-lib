import Langlands.Endoscopy.EllipticSL2.TraceImage
import Langlands.Endoscopy.EllipticSL2.CharacterCompatibility
import Langlands.Endoscopy.EllipticSL2.CharacterImage
import Langlands.Endoscopy.EllipticSL2.CharacterMatching
import Langlands.Endoscopy.EllipticSL2.RealSeries

/-! # Simultaneous character images for arbitrary families of elliptic SL₂ tori -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology


section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

/-- Intrinsic conditions on the character integrals of a family of real transfers. -/
def RealTransferCoefficients (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ) : Prop :=
  (∀ i, RapidRealCoefficients (c i)) ∧ GeneratorCompatible d (fun i => realLambda (a i)) t c

variable (f₀ : groupTests) (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ)

theorem exists_realTransfers_coefficients_iff :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧ ∀ i,
      characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val = c i) ↔
    RealTransferCoefficients d a t c := by
  have hs := fun i => charactersSeparate_realTorus (d i)
  constructor
  · rintro ⟨f,_,hf⟩
    rw [← funext hf]
    exact ⟨fun i => rapidRealCoefficients_characterIntegral (dt i) _,
      (traceCompatible_iff_generatorCompatible d _ t dt hs
        (fun i => test_continuous (coords_continuous (d i))
          (realTransfer (a i) μ (dt i) (t i) f))).mp (traceCompatible_realTransfer μ d dt a t f)⟩
  · rintro ⟨hr,hc⟩
    let g : ∀ i, torusTests (d i) := fun i => ⟨_,realCharacterSeries_mem_torusTests (dt i) (c i) (hr i)⟩
    have he (i : ι) : characterIntegral (dt i) (g i).val = c i :=
      characterIntegral_realCharacterSeries (dt i) (c i) (hr i)
    have ht := (exists_realTransfers_iff_traceCompatible μ d dt a t f₀ g).mpr
      ((traceCompatible_iff_generatorCompatible d _ t dt hs
        (fun i => test_continuous (coords_continuous (d i)) (g i))).mpr (by simpa only [he] using hc))
    simp_rw [allRealTransfers_iff] at ht
    obtain ⟨f,hf,hg⟩ := ht
    exact ⟨f,hf,fun i => by rw [← hg i, he]⟩

theorem exists_realTransfers_characterIntegrals_iff_generatorCompatible :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i)
        (realGenuineTransfer (a i) μ (dt i) (t i) f).val
        (fun ρ => (realAuxiliaryTransfer (a i) μ (dt i) (t i) (auxiliaryCharacter_smooth ρ) f).val)
        (c i)) ↔ RealTransferCoefficients d a t c := by
  simp_rw [realTransfer_hasCharacterIntegrals_iff]
  exact exists_realTransfers_coefficients_iff μ d dt a t f₀ c

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance traceCharacterImageTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance traceCharacterImageValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance traceCharacterImageLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance traceCharacterImageCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance traceCharacterImageProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

private local instance traceCharacterImageTotallyDisconnected (d : F.Carrier) : TotallyDisconnectedSpace (Torus d) := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  have h := hS.image _ ((extensionCoordinates d).continuous.comp
    (Units.continuous_val.comp (torus_val_continuous d))).continuousOn
  exact Subtype.ext (Units.ext ((extensionCoordinates d).injective
    (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))))

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

/-- Intrinsic conditions on the character integrals of a family of p-adic transfers. -/
def PadicTransferCoefficients (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ) : Prop :=
  (∀ i, (Function.support (c i)).Finite) ∧ GeneratorCompatible d (fun i => padicLambda (d i) (ψ i)) t c

variable (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ)

theorem exists_padicTransfers_coefficients_iff :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f) = c i) ↔
    PadicTransferCoefficients d ψ t c := by
  have hs := fun i => charactersSeparate_nonarchimedeanTorus (d i)
  constructor
  · rintro ⟨f,_,hf⟩
    rw [← funext hf]
    exact ⟨fun i => characterIntegral_support_finite (dt i) _,
      (traceCompatible_iff_generatorCompatible d _ t dt hs
        (fun i => (padicTransfer (d i) (ψ i) μ (dt i) (t i) f).continuous)).mp
        (traceCompatible_padicTransfer μ d dt ψ t f)⟩
  · rintro ⟨hr,hc⟩
    let g : ∀ i, SchwartzBruhat (Torus (d i)) := fun i =>
      ⟨_,characterPolynomial_isLocallyConstant (dt i) (c i) (hr i),HasCompactSupport.of_compactSpace _⟩
    have he (i : ι) : characterIntegral (dt i) (g i) = c i :=
      funext (characterIntegral_polynomial (dt i) (c i) (hr i))
    have ht := (exists_padicTransfers_iff_traceCompatible μ d dt ψ t f₀ g).mpr
      ((traceCompatible_iff_generatorCompatible d _ t dt hs
        (fun i => (g i).continuous)).mpr (by simpa only [he] using hc))
    simp_rw [allPadicTransfers_iff] at ht
    obtain ⟨f,hf,hg⟩ := ht
    exact ⟨f,hf,fun i => by rw [← hg i, he]⟩

theorem exists_padicTransfers_characterIntegrals_iff_generatorCompatible :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i)
        (padicGenuineTransfer μ (dt i) (ψ i) (t i) f).val
        (fun ρ => (padicAuxiliaryTransfer μ (dt i) (ψ i) (t i)
          (ρ := ρ.toMonoidHom) ρ.continuous f).val) (c i)) ↔ PadicTransferCoefficients d ψ t c := by
  simp_rw [padicTransfer_hasCharacterIntegrals_iff]
  exact exists_padicTransfers_coefficients_iff μ d dt ψ t f₀ c

end Padic

end Langlands.Endoscopy.EllipticSL2
