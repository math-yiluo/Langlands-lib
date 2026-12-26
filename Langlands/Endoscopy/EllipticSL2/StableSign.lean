import Langlands.Endoscopy.EllipticSL2.StableFunctionals
import Langlands.Endoscopy.EllipticSL2.CentralOrbit

/-! # Prescribing central sign at arbitrary regular stable data -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

section Sign

variable {F : Type} [NontriviallyNormedField F] [MeasurableSpace (SL(2, F))]
  [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F)))

/-- The stable data of `f` have sign `ε` under translation by `-I`. -/
def HasStableSign (ε : ℂ) (f : SL(2, F) → ℂ) : Prop :=
  ∀ L, IsRegularStableFunctional μ L → L (fun x => f (-x)) = ε * L f

variable [ProperSpace F] [μ.IsHaarMeasure] {ε : ℂ} {T : Submodule ℂ (SL(2, F) → ℂ)}

theorem hasSignRepresentative_iff_stableSign (hε : ε ^ 2 = 1)
    (J : Module.End ℂ T) (hJ : Function.Involutive J) (hj : ∀ g x, (J g).val x = g.val (-x))
    (hT : ∀ g : T, Continuous g.val ∧ HasCompactSupport g.val)
    (s : Setoid T) (hs : ∀ f g, s.r f g ↔ ∀ L, IsRegularStableFunctional μ L → L f.val = L g.val)
    (f : T) : HasSignRepresentative (fun g : T => g.val) ε (Quotient.mk s f) ↔
      HasStableSign μ ε f.val := by
  constructor
  · rintro ⟨g,hg,he⟩ L hL
    have heq := (hs g f).mp (Quotient.exact he)
    have hsmul := hL.add_smul (hT g).1 (hT g).2 (hT g).1 (hT g).2 ε 0
    simp only [zero_smul, add_zero, zero_mul] at hsmul
    refine (heq _ hL.neg).symm.trans ?_
    rw [show (fun x => g.val (-x)) = ε • g.val from funext hg, hsmul, heq _ hL]
  · intro h
    let g := centralAverage J ε f
    have hg : J g = ε • g := centralAverage_sign J ε hJ hε f
    refine ⟨g, fun x => (hj g x).symm.trans (congrArg (fun w : T => w.val x) hg),
      Quotient.sound ((hs g f).mpr ?_)⟩
    intro L hL
    have hv : g.val = (2 : ℂ)⁻¹ • f.val + ((2 : ℂ)⁻¹ * ε) • (J f).val := by
      unfold g
      rw [centralAverage_apply, smul_add, smul_smul]
      rfl
    rw [hv, hL.add_smul (hT f).1 (hT f).2 (hT (J f)).1 (hT (J f)).2,
      funext (hj f), h L hL]
    linear_combination (L f.val / 2) * hε

end Sign

private theorem prescribed_at_stable_class {X : Type*} {F : Type} [Field F]
    (read : X → SL(2, F) → ℂ) (s : Setoid X) (ε : ℂ) (f₀ : X) (R : X → Prop) (P : Prop)
    (h : ∀ w, HasCentralSign ε (read w) →
      ((∃ f, HasCentralSign ε (read f) ∧ s.r f w ∧ R f) ↔ P)) :
    (∃ f, HasCentralSign ε (read f) ∧ s.r f f₀ ∧ R f) ↔
      HasSignRepresentative read ε (Quotient.mk s f₀) ∧ P := by
  constructor
  · rintro ⟨f,hf,hs,hr⟩
    exact ⟨⟨f,hf,Quotient.sound hs⟩,(h f hf).mp ⟨f,hf,s.refl f,hr⟩⟩
  · rintro ⟨⟨w,hw,he⟩,hp⟩
    obtain ⟨f,hf,hs,hr⟩ := (h w hw).mpr hp
    exact ⟨f,hf,s.trans hs (Quotient.exact he),hr⟩

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

variable {ε : ℂ} (hε : ε ^ 2 = 1) (f₀ : groupTests)

include hε in
theorem realStableSign_iff :
    HasSignRepresentative (fun f : groupTests => f.val) ε (Quotient.mk (realStableSetoid μ) f₀) ↔
      HasStableSign μ ε f₀.val := by
  apply hasSignRepresentative_iff_stableSign μ hε realNegTest realNegTest_involutive
    (fun _ _ => rfl) (fun g => ⟨test_continuous matrixCoords_proper.continuous g,g.property.1⟩)
  intro g k
  exact sameStable_iff_eq_functionals (μ := μ) (fun d _ => (localStatement.2.1 d).1)
      (test_continuous matrixCoords_proper.continuous g) g.property.1
      (test_continuous matrixCoords_proper.continuous k) k.property.1

include hε in
theorem exists_realTransfers_iff_stableSign (g : ∀ i, torusTests (d i)) :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧
      ∀ i, AllRealTransfers (a i) μ (dt i) (t i) f (g i)) ↔
    HasStableSign μ ε f₀.val ∧
      CentralTraceCompatible d dt (fun i => realLambda (a i)) t ε (fun i => (g i).val) := by
  rw [← realStableSign_iff μ hε f₀]
  exact prescribed_at_stable_class (fun f : groupTests => f.val) (realStableSetoid μ) ε f₀ _ _
    (fun w hw => exists_realTransfers_central_iff μ d dt a t hε w hw g)

include hε in
theorem exists_realTransfers_characterIntegrals_iff_stableSign (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ) :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i)
        (realGenuineTransfer (a i) μ (dt i) (t i) f).val
        (fun ρ => (realAuxiliaryTransfer (a i) μ (dt i) (t i) (auxiliaryCharacter_smooth ρ) f).val)
        (c i)) ↔
    HasStableSign μ ε f₀.val ∧ RealTransferCoefficients d a t c ∧
      ∀ i, CentralSupport ε (c i) := by
  rw [← realStableSign_iff μ hε f₀]
  exact prescribed_at_stable_class (fun f : groupTests => f.val) (realStableSetoid μ) ε f₀ _ _
    (fun w hw => exists_realTransfers_central_characterIntegrals_iff μ d dt a t hε w hw c)

end Real

section Padic

set_option maxHeartbeats 800000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance stableSignTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance stableSignValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance stableSignLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance stableSignCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField

private local instance stableSignProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

variable {ε : ℂ} (hε : ε ^ 2 = 1) (f₀ : SchwartzBruhat (SL(2, F.Carrier)))

include hε in
theorem padicStableSign_iff :
    HasSignRepresentative (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f) ε (Quotient.mk (padicStableSetoid μ) f₀) ↔
      HasStableSign μ ε f₀ := by
  apply hasSignRepresentative_iff_stableSign μ hε negTest negTest_involutive
    (fun _ _ => rfl) (fun g => ⟨g.property.1.continuous,g.property.2⟩)
  intro g k
  exact sameStable_iff_eq_functionals (μ := μ) (fun d _ => (localStatement.1 F.Carrier d).1)
      g.property.1.continuous g.property.2 k.property.1.continuous k.property.2

include hε in
theorem exists_padicTransfers_iff_stableSign (g : ∀ i, SchwartzBruhat (Torus (d i))) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧ SameRegularStableIntegrals μ f f₀ ∧
      ∀ i, AllPadicTransfers μ (dt i) (ψ i) (t i) f (g i)) ↔
    HasStableSign μ ε f₀ ∧
      CentralTraceCompatible d dt (fun i => padicLambda (d i) (ψ i)) t ε (fun i => g i) := by
  rw [← padicStableSign_iff μ hε f₀]
  exact prescribed_at_stable_class (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f) (padicStableSetoid μ) ε f₀ _ _
    (fun w hw => exists_padicTransfers_central_iff μ d dt ψ t hε w hw g)

include hε in
theorem exists_padicTransfers_characterIntegrals_iff_stableSign (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧ SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i)
        (padicGenuineTransfer μ (dt i) (ψ i) (t i) f).val
        (fun ρ => (padicAuxiliaryTransfer μ (dt i) (ψ i) (t i)
          (ρ := ρ.toMonoidHom) ρ.continuous f).val) (c i)) ↔
    HasStableSign μ ε f₀ ∧ PadicTransferCoefficients d ψ t c ∧
      ∀ i, CentralSupport ε (c i) := by
  rw [← padicStableSign_iff μ hε f₀]
  exact prescribed_at_stable_class (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f) (padicStableSetoid μ) ε f₀ _ _
    (fun w hw => exists_padicTransfers_central_characterIntegrals_iff μ d dt ψ t hε w hw c)

end Padic

end Langlands.Endoscopy.EllipticSL2
