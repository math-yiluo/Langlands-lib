import Langlands.Endoscopy.EllipticSL2.CharacterCoefficients
import Langlands.Endoscopy.EllipticSL2.ComparisonIntegral
import Langlands.Endoscopy.EllipticSL2.PadicComparison
import Langlands.Endoscopy.EllipticSL2.PadicRegular
import Langlands.Endoscopy.EllipticSL2.RealComparison
import Langlands.Endoscopy.EllipticSL2.RealCharacter

/-! # Character integrals of elliptic transfers with prescribed stable orbital integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

section Integrals

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))

/-- Prescribe all character evaluations, simultaneously on the genuine cover and
on the quotient by scalars for each continuous auxiliary twist. -/
def HasCharacterIntegrals (φ : genuineSpace d)
    (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom)
    (c : (Torus d →ₜ* ℂˣ) → ℂ) : Prop :=
  ∀ θ : Torus d →ₜ* ℂˣ,
    (∀ [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)],
      ∫ p, φ.val p * ((genuineCharacterEquiv hl θ).val p : ℂ) ∂rootCoverMeasure dt hl = c θ) ∧
    ∀ (ρ : (Extension d)ˣ →ₜ* ℂˣ) [MeasurableSpace (auxiliaryQuotient d)]
        [BorelSpace (auxiliaryQuotient d)],
      ∫ q, auxiliaryCharacterProduct ρ (A ρ) (auxiliaryDual ρ θ) q
        ∂auxiliaryQuotientMeasure dt = c θ

theorem hasCharacterIntegrals_iff {g : Torus d → ℂ} (hg : Continuous g)
    (c : (Torus d →ₜ* ℂˣ) → ℂ) :
    HasCharacterIntegrals hl dt (genuineEquiv hl g)
      (fun ρ => auxiliaryLift ρ.toMonoidHom g) c ↔ characterIntegral dt g = c := by
  constructor
  · intro h
    let : MeasurableSpace (rootCover d) := borel _
    have : BorelSpace (rootCover d) := ⟨rfl⟩
    exact funext fun θ => (integral_genuineEquiv hl dt θ hg).symm.trans (h θ).1
  · intro h θ
    exact ⟨fun {_ _} => (integral_genuineEquiv hl dt θ hg).trans (congrFun h θ),
      fun ρ {_ _} => (integral_auxiliaryLift ρ dt θ g).trans (congrFun h θ)⟩

end Integrals

private theorem torus_secondCountable {F : Type} [NormedField F] [ProperSpace F] (d : F) :
    SecondCountableTopology (Torus d) :=
  (embed_isEmbedding d).secondCountableTopology

attribute [local instance] torus_secondCountable

section Real

open RealSheets

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (a : ℝˣ)
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) (t : ℝˣ)
  (c : (Torus d →ₜ* ℂˣ) → ℂ)

theorem realTransfer_hasCharacterIntegrals_iff (f : groupTests) :
    HasCharacterIntegrals (localStatement.2.1 d).1 dt (realGenuineTransfer a μ dt t f).val
      (fun ρ => (realAuxiliaryTransfer a μ dt t (auxiliaryCharacter_smooth ρ) f).val) c ↔
      characterIntegral dt (realTransfer a μ dt t f).val = c :=
  hasCharacterIntegrals_iff _ dt (test_continuous (coords_continuous d) (realTransfer a μ dt t f)) c

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [BorelSpace (Torus d)] in
theorem characterPolynomial_mem_torusTests (hc : (Function.support c).Finite) :
    characterPolynomial dt c hc ∈ torusTests d := by
  unfold characterPolynomial
  have h : (∑ θ ∈ hc.toFinset, (c θ / (dt.real Set.univ : ℂ)) •
      (fun z : Torus d => (θ⁻¹ z : ℂ))) ∈ torusTests d := by
    exact Submodule.sum_mem _ fun θ _ => Submodule.smul_mem _ _ <|
      (torusCharacter_smooth_iff θ⁻¹.toMonoidHom).mpr θ⁻¹.continuous
  convert h using 1
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable [dt.IsHaarMeasure]

/-- Real interpolation for a finitely supported family of character integrals. -/
theorem exists_realTransfer_characterIntegrals_iff (f₀ : groupTests)
    (hc : (Function.support c).Finite) :
    (∃ f, SameRealRegularIntegrals μ f f₀ ∧
      HasCharacterIntegrals (localStatement.2.1 d).1 dt (realGenuineTransfer a μ dt t f).val
        (fun ρ => (realAuxiliaryTransfer a μ dt t (auxiliaryCharacter_smooth ρ) f).val) c) ↔
    ∀ θ, c θ⁻¹ = c θ := by
  simp_rw [realTransfer_hasCharacterIntegrals_iff]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact characterIntegral_inv dt (realTransfer_inv a μ dt t f)
  · intro he
    let g : torusTests d := ⟨_, characterPolynomial_mem_torusTests dt c hc⟩
    obtain ⟨f,hf,hg⟩ := (exists_realTransfer_fixed_regular_iff μ a dt t f₀ g).mpr
      (characterPolynomial_inv dt c hc he)
    refine ⟨f,hf,?_⟩
    rw [hg]
    exact funext (characterIntegral_polynomial dt c hc)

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

private local instance (d : F.Carrier) : TotallyDisconnectedSpace (Torus d) := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  have h := hS.image _ ((extensionCoordinates d).continuous.comp
    (Units.continuous_val.comp (torus_val_continuous d))).continuousOn
  exact Subtype.ext (Units.ext ((extensionCoordinates d).injective
    (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))))

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

set_option maxHeartbeats 1600000

theorem padicTransfer_hasCharacterIntegrals_iff {d : F.Carrier} [Fact (¬ IsSquare d)]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
    (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ) (f : SchwartzBruhat (SL(2, F.Carrier)))
    (c : (Torus d →ₜ* ℂˣ) → ℂ) :
    HasCharacterIntegrals (localStatement.1 F.Carrier d).1 dt (padicGenuineTransfer μ dt ψ t f).val
      (fun ρ => (padicAuxiliaryTransfer μ dt ψ t (ρ := ρ.toMonoidHom) ρ.continuous f).val) c ↔
      characterIntegral dt (padicTransfer d ψ μ dt t f) = c :=
  hasCharacterIntegrals_iff _ dt (padicTransfer d ψ μ dt t f).continuous c

variable {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) (ψ : ι → NontrivialAdditiveCharacter F)
  (t : ι → F.Carrierˣ) [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j))
  (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ)

include hd in
/-- The full simultaneous p-adic image in character coordinates, at fixed regular stable integrals. -/
theorem exists_padicTransfers_characterIntegrals_iff :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i)
        (padicGenuineTransfer μ (dt i) (ψ i) (t i) f).val
        (fun ρ => (padicAuxiliaryTransfer μ (dt i) (ψ i) (t i)
          (ρ := ρ.toMonoidHom) ρ.continuous f).val) (c i)) ↔
    ∀ i, (Function.support (c i)).Finite ∧ ∀ θ, c i θ⁻¹ = c i θ := by
  simp_rw [padicTransfer_hasCharacterIntegrals_iff]
  constructor
  · rintro ⟨f, _, h⟩ i
    exact (exists_even_characterIntegral_iff (dt i) (c i)).mp
      ⟨_, padicTransfer_inv (ψ i) μ (dt i) (t i) f, h i⟩
  · intro h
    choose g hg he using fun i => (exists_even_characterIntegral_iff (dt i) (c i)).mpr (h i)
    obtain ⟨f,hf,ht⟩ := (exists_padicTransfers_fixed_regular_iff μ d dt ψ t hd f₀ g).mpr hg
    refine ⟨f,hf,fun i => ?_⟩
    rw [← (allPadicTransfers_iff μ (dt i) (ψ i) (t i) f (g i)).mp (ht i)]
    exact he i

end Padic

end Langlands.Endoscopy.EllipticSL2
