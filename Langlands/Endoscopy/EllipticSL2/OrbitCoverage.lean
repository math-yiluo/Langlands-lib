import Langlands.Endoscopy.EllipticSL2.OmittedClass
import Langlands.Endoscopy.EllipticSL2.OrbitSeparation
import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof

/-! # Which elliptic transfers detect all regular orbital integrals? -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

open _root_.Langlands.Endoscopy.EllipticSL2.Geometric

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable orbitBorel
attribute [local instance high] torusTopology orbitMeasurable

/-- Every nonsquare class occurs among the parameters. Repetitions are allowed. -/
def CoversEllipticClasses {K : Type*} [Field K] {ι : Type*} (d : ι → K) : Prop :=
  ∀ e : K, ¬ IsSquare e → ∃ i, IsSquare (e * d i)

theorem not_coversEllipticClasses_iff {K : Type*} [Field K] {ι : Type*} (d : ι → K) :
    ¬ CoversEllipticClasses d ↔ ∃ e : K, ¬ IsSquare e ∧ OmitsSquareClass d e := by
  simp only [CoversEllipticClasses, OmitsSquareClass, not_forall, not_exists, exists_prop]

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

theorem SameRegularOrbits.realTransfer_eq {e : ℝ} [Fact (¬ IsSquare e)]
    [MeasurableSpace (Torus e)] [BorelSpace (Torus e)] (de : Measure (Torus e)) [de.IsHaarMeasure]
    (b s : ℝˣ) {f g : groupTests} (h : SameRegularOrbits μ f.val g.val) :
    realTransfer b μ de s f = realTransfer b μ de s g := by
  obtain ⟨m,hm,heq⟩ := exists_realTransfer b μ de s
  have ht (x : groupTests) := test_continuous (coords_continuous e) (realTransfer b μ de s x)
  apply Subtype.ext
  exact eq_of_characterIntegral_eq de (charactersSeparate_realTorus e) (ht f) (ht g)
    (h.coefficients (localStatement.2.1 e).1 (neg_one_not_norm e) hm
      (ht f) (ht g) ((heq f _).mpr rfl) ((heq g _).mpr rfl))

/-- Detection by the regular stable integrals and the indicated elliptic character
integrals, at any one reference test, is equivalent to coverage of the nonsquare classes. -/
theorem realOrbitDetection_iff (f₀ : groupTests) :
    (∀ f : groupTests, SameRealRegularIntegrals μ f f₀ →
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
    let g : torusTests e := ⟨fun _ => c, HasCompactSupport.of_compactSpace _,
      fun _ => c, contDiff_const, rfl⟩
    obtain ⟨f,hf,hg,hi⟩ := exists_realTransfer_omitted μ d dt a t ho de 1 1 f₀ g (fun _ => rfl)
    have hr := h f hf (fun i => by rw [hi i])
    have hge := hg.symm.trans (SameRegularOrbits.realTransfer_eq μ de 1 1 hr)
    have hc : (realTransfer 1 μ de 1 f₀).val 1 + 1 = (realTransfer 1 μ de 1 f₀).val 1 :=
      congrArg (fun x : torusTests e => x.val 1) hge
    exact one_ne_zero (add_left_cancel (hc.trans (add_zero _).symm))
  · intro hd f hs hc
    exact (sameRegularOrbits_iff_real μ d dt a t hd f f₀).mpr ⟨hs,hc⟩

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance orbitCoverageTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance orbitCoverageValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance orbitCoverageLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance orbitCoverageCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance orbitCoverageProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

theorem SameRegularOrbits.padicTransfer_eq {e : F.Carrier} [Fact (¬ IsSquare e)]
    [MeasurableSpace (Torus e)] [BorelSpace (Torus e)] (de : Measure (Torus e)) [de.IsHaarMeasure]
    (b : NontrivialAdditiveCharacter F) (s : F.Carrierˣ) {f g : SchwartzBruhat (SL(2, F.Carrier))}
    (h : SameRegularOrbits μ f g) : padicTransfer e b μ de s f = padicTransfer e b μ de s g := by
  obtain ⟨u,hu,m,hm,heq⟩ := exists_padicTransfer b μ de s
  have ht (x : SchwartzBruhat (SL(2, F.Carrier))) := (padicTransfer e b μ de s x).continuous
  apply Subtype.ext
  exact eq_of_characterIntegral_eq de (charactersSeparate_nonarchimedeanTorus e) (ht f) (ht g)
    (h.coefficients (localStatement.1 F.Carrier e).1 hu hm
      (ht f) (ht g) ((heq f _).mpr rfl) ((heq g _).mpr rfl))

/-- The p-adic detection criterion holds for arbitrary families and any fixed reference test. -/
theorem padicOrbitDetection_iff (f₀ : SchwartzBruhat (SL(2, F.Carrier))) :
    (∀ f : SchwartzBruhat (SL(2, F.Carrier)), SameRegularStableIntegrals μ f f₀ →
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
    let g : SchwartzBruhat (Torus e) := ⟨fun _ => c, IsLocallyConstant.const c,
      HasCompactSupport.of_compactSpace _⟩
    obtain ⟨f,hf,hg,hi⟩ := exists_padicTransfer_omitted μ d dt ψ t ho de b 1 f₀ g (fun _ => rfl)
    have hr := h f hf (fun i => by rw [hi i])
    have hge := hg.symm.trans (SameRegularOrbits.padicTransfer_eq μ de b 1 hr)
    have hc : padicTransfer e b μ de 1 f₀ 1 + 1 = padicTransfer e b μ de 1 f₀ 1 :=
      congrArg (fun x : SchwartzBruhat (Torus e) => x 1) hge
    exact one_ne_zero (add_left_cancel (hc.trans (add_zero _).symm))
  · intro hd f hs hc
    exact (sameRegularOrbits_iff_padic μ d dt ψ t hd f f₀).mpr ⟨hs,hc⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
