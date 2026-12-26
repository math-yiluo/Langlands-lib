import Langlands.Endoscopy.EllipticSL2.CentralOmission
import Langlands.Endoscopy.EllipticSL2.CentralCoefficients
import Langlands.Endoscopy.EllipticSL2.OrbitProduct

/-! # Detection and independent coordinates for the central part of the orbital quotient -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

open _root_.Langlands.Endoscopy.EllipticSL2.Geometric

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable orbitBorel
attribute [local instance high] torusTopology orbitMeasurable

section Restriction

variable {F : Type} [Field F] {X Y : Type*} (read : X → SL(2, F) → ℂ) (ε : ℂ)

/-- Classes admitting a test representative of prescribed sign. -/
def HasSignRepresentative {s : Setoid X} (x : Quotient s) : Prop :=
  ∃ f, HasCentralSign ε (read f) ∧ Quotient.mk s f = x

private def restrictOrbitProduct {s t : Setoid X} {P : Y → Prop}
    (e : Quotient s ≃ Quotient t × Subtype P) (Q : Y → Prop)
    (hfst : ∀ f, (e (Quotient.mk s f)).1 = Quotient.mk t f)
    (him : ∀ f₀, HasCentralSign ε (read f₀) → ∀ y,
      (∃ f, HasCentralSign ε (read f) ∧ t.r f f₀ ∧ (e (Quotient.mk s f)).2.val = y) ↔ P y ∧ Q y) :
    {x : Quotient s // HasSignRepresentative read ε x} ≃
      {x : Quotient t // HasSignRepresentative read ε x} × {c : Subtype P // Q c.val} := by
  refine (e.subtypeEquiv (q := fun z => HasSignRepresentative read ε z.1 ∧ Q z.2.val) ?_).trans
    (Equiv.subtypeProdEquivProd (α := Quotient t) (β := Subtype P)
      (p := HasSignRepresentative read ε) (q := fun c => Q c.val))
  intro x
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,hf,(hfst f).symm⟩,((him f hf _).mp ⟨f,hf,t.refl f,rfl⟩).2⟩
  · rintro ⟨⟨f₀,h₀,he⟩,hc⟩
    obtain ⟨f,hf,ht,hc'⟩ := (him f₀ h₀ (e x).2.val).mpr ⟨(e x).2.property,hc⟩
    exact ⟨f,hf,e.injective (Prod.ext ((hfst f).trans ((Quotient.sound ht).trans he))
      (Subtype.ext hc'))⟩

end Restriction

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

variable {ε : ℂ} (hε : ε ^ 2 = 1)

include hε in
theorem realCentralOrbitDetection_iff (f₀ : groupTests)
    (h₀ : HasCentralSign ε f₀.val) :
    (∀ f : groupTests, HasCentralSign ε f.val →
      SameRealRegularIntegrals μ f f₀ →
      (∀ i, characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val =
        characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f₀).val) →
      SameRegularOrbits μ f.val f₀.val) ↔ CoversEllipticClasses d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨e,he,ho⟩ := (not_coversEllipticClasses_iff d).mp hn
    let _ : Fact (¬ IsSquare e) := ⟨he⟩
    let _ := borel (Torus e)
    let _ : BorelSpace (Torus e) := ⟨rfl⟩
    let de : Measure (Torus e) := Measure.haar
    let c := (realTransfer 1 μ de 1 f₀).val 1 + 1
    obtain ⟨g,hs,hg,hc⟩ := exists_central_torus_test (charactersSeparate_realTorus e)
      (torusTests e) (fun θ => (torusCharacter_smooth_iff θ.toMonoidHom).mpr θ.continuous) hε c
    obtain ⟨f,hf,hf₀,hg',hi⟩ := exists_realTransfer_central_omitted μ d dt a t ho de 1 1
      hε f₀ h₀ g hs hg
    have hr := h f hf hf₀ (fun i => by rw [hi i])
    have hge := hg'.symm.trans (SameRegularOrbits.realTransfer_eq μ de 1 1 hr)
    have heq : c = (realTransfer 1 μ de 1 f₀).val 1 :=
      hc.symm.trans (congrArg (fun x : torusTests e => x.val 1) hge)
    exact one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))
  · intro hd f _ hs hc
    exact (sameRegularOrbits_iff_real μ d dt a t hd f f₀).mpr ⟨hs,hc⟩

/-- Stable classes with a sign representative and coefficient families with
the corresponding support condition vary independently. -/
def realCentralOrbitProduct (hε : ε ^ 2 = 1) (hd : CoversEllipticClasses d) :
    {x : Quotient (regularOrbitSetoid μ (fun f : groupTests => f.val)) //
      HasSignRepresentative (fun f : groupTests => f.val) ε x} ≃
    {x : Quotient (realStableSetoid μ) // HasSignRepresentative (fun f : groupTests => f.val) ε x} ×
      {c : {y // RealTransferCoefficients d a t y} // ∀ i, CentralSupport ε (c.val i)} :=
  restrictOrbitProduct _ _ (realOrbitProduct μ d dt a t hd) _
    (realOrbitProduct_fst μ d dt a t hd) (fun f₀ h₀ c => by
      rw [← exists_realTransfers_central_coefficients_iff μ d dt a t hε f₀ h₀ c]
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => funext_iff)

@[simp] theorem realCentralOrbitProduct_fst (hε : ε ^ 2 = 1) (hd : CoversEllipticClasses d)
    (f : groupTests) (hf : HasCentralSign ε f.val) :
    (realCentralOrbitProduct μ d dt a t hε hd ⟨Quotient.mk _ f,⟨f,hf,rfl⟩⟩).1.val =
      Quotient.mk (realStableSetoid μ) f := rfl

@[simp] theorem realCentralOrbitProduct_snd (hε : ε ^ 2 = 1) (hd : CoversEllipticClasses d)
    (f : groupTests) (hf : HasCentralSign ε f.val) (i : ι) :
    (realCentralOrbitProduct μ d dt a t hε hd ⟨Quotient.mk _ f,⟨f,hf,rfl⟩⟩).2.val.val i =
      characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val := rfl

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance centralOrbitTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance centralOrbitValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance centralOrbitLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance centralOrbitCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance centralOrbitProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

private local instance centralOrbitTotallyDisconnected (d : F.Carrier) : TotallyDisconnectedSpace (Torus d) := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  have h := hS.image _ ((extensionCoordinates d).continuous.comp
    (Units.continuous_val.comp (torus_val_continuous d))).continuousOn
  exact Subtype.ext (Units.ext ((extensionCoordinates d).injective
    (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))))

variable {ε : ℂ} (hε : ε ^ 2 = 1)

include hε in
theorem padicCentralOrbitDetection_iff (f₀ : SchwartzBruhat (SL(2, F.Carrier)))
    (h₀ : HasCentralSign ε f₀) :
    (∀ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f →
      SameRegularStableIntegrals μ f f₀ →
      (∀ i, characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f) =
        characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f₀)) →
      SameRegularOrbits μ f f₀) ↔ CoversEllipticClasses d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨e,he,ho⟩ := (not_coversEllipticClasses_iff d).mp hn
    let _ : Fact (¬ IsSquare e) := ⟨he⟩
    let _ := borel (Torus e)
    let _ : BorelSpace (Torus e) := ⟨rfl⟩
    let de : Measure (Torus e) := Measure.haar
    obtain ⟨b⟩ := padicUnitaryAdditiveCharacterExists F F.canonicalTopologicalData
    let c := padicTransfer e b μ de 1 f₀ 1 + 1
    obtain ⟨g,hs,hg,hc⟩ := exists_central_torus_test (charactersSeparate_nonarchimedeanTorus e)
      (schwartzBruhatSubmodule (Torus e)) (fun θ => ⟨continuousCharacter_isLocallyConstant θ,
        HasCompactSupport.of_compactSpace _⟩) hε c
    obtain ⟨f,hf,hf₀,hg',hi⟩ := exists_padicTransfer_central_omitted μ d dt ψ t ho de b 1
      hε f₀ h₀ g hs hg
    have hr := h f hf hf₀ (fun i => by rw [hi i])
    have hge := hg'.symm.trans (SameRegularOrbits.padicTransfer_eq μ de b 1 hr)
    have heq : c = (padicTransfer e b μ de 1 f₀) 1 :=
      hc.symm.trans (congrArg (fun x : SchwartzBruhat (Torus e) => x 1) hge)
    exact one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))
  · intro hd f _ hs hc
    exact (sameRegularOrbits_iff_padic μ d dt ψ t hd f f₀).mpr ⟨hs,hc⟩

/-- Stable classes with a sign representative and coefficient families with
the corresponding support condition vary independently. -/
def padicCentralOrbitProduct (hε : ε ^ 2 = 1) (hd : CoversEllipticClasses d) :
    {x : Quotient (regularOrbitSetoid μ (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f)) //
      HasSignRepresentative (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f) ε x} ≃
    {x : Quotient (padicStableSetoid μ) // HasSignRepresentative (fun f : SchwartzBruhat (SL(2, F.Carrier)) => ⇑f) ε x} ×
      {c : {y // PadicTransferCoefficients d ψ t y} // ∀ i, CentralSupport ε (c.val i)} :=
  restrictOrbitProduct _ _ (padicOrbitProduct μ d dt ψ t hd) _
    (padicOrbitProduct_fst μ d dt ψ t hd) (fun f₀ h₀ c => by
      rw [← exists_padicTransfers_central_coefficients_iff μ d dt ψ t hε f₀ h₀ c]
      exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => funext_iff)

@[simp] theorem padicCentralOrbitProduct_fst (hε : ε ^ 2 = 1) (hd : CoversEllipticClasses d)
    (f : SchwartzBruhat (SL(2, F.Carrier))) (hf : HasCentralSign ε f) :
    (padicCentralOrbitProduct μ d dt ψ t hε hd ⟨Quotient.mk _ f,⟨f,hf,rfl⟩⟩).1.val =
      Quotient.mk (padicStableSetoid μ) f := rfl

@[simp] theorem padicCentralOrbitProduct_snd (hε : ε ^ 2 = 1) (hd : CoversEllipticClasses d)
    (f : SchwartzBruhat (SL(2, F.Carrier))) (hf : HasCentralSign ε f) (i : ι) :
    (padicCentralOrbitProduct μ d dt ψ t hε hd ⟨Quotient.mk _ f,⟨f,hf,rfl⟩⟩).2.val.val i =
      characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f) := rfl

end Padic

end Langlands.Endoscopy.EllipticSL2
