import Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof

/-! # Normalized fibres at stably conjugate similitudes -/

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open MeasureTheory Set

open private ordinaryFibre twistedFibre from
  Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private ordinaryFrameEquiv ordinaryFrameEquiv_matrixUnit twistedFrameEquiv from
  Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof

namespace Langlands.BaseChange.Unitary.SimilitudeRegularFibreChoices

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

private def relabelRepresentatives {G : Type*} [Group G] {θ : G →* G} {X Y : Set G}
    (h : X = Y) (r : ConjugacyRepresentatives θ X) : ConjugacyRepresentatives θ Y where
  count := r.count
  rep i := ⟨(r.rep i).val, h ▸ (r.rep i).property⟩
  covers y := r.covers ⟨y.val, h.symm ▸ y.property⟩
  distinct := r.distinct

private def relabelMeasures {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {μ : Measure G} {X Y : Set G}
    (h : X = Y) (o : RegularOrbitalMeasures θ μ X) : RegularOrbitalMeasures θ μ Y where
  centralizer y := o.centralizer ⟨y.val, h.symm ▸ y.property⟩
  quotient y := o.quotient ⟨y.val, h.symm ▸ y.property⟩
  haar y := o.haar ⟨y.val, h.symm ▸ y.property⟩
  rightInvariant y := o.rightInvariant ⟨y.val, h.symm ▸ y.property⟩
  compatible y := o.compatible ⟨y.val, h.symm ▸ y.property⟩

private theorem conj_reframe {G : Type*} [Group G] {c x y : G}
    (h : MulAut.conj c x = y) (a : G) : MulAut.conj (a * c⁻¹) y = MulAut.conj a x := by
  rw [← h]
  simp only [MulAut.conj_apply, mul_inv_rev, inv_inv]
  group

private theorem map_map_eq_of_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A)
    {e : A → B} {f : B → C} {g : A → C}
    (he : Measurable e) (hf : Measurable f) (h : ∀ t, f (e t) = g t) :
    (μ.map e).map f = μ.map g :=
  (Measure.map_map hf he).trans (congrArg (fun f' => μ.map f') (funext h))

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

/-- A stable frame between two regular parameters transports the reference
Haar measure and keeps both lists of representatives and their orbital measures. -/
theorem exists_measures_of_stablyConjugate {γ x : D.base.G}
    {hγ : D.base.IsRegularSemisimple γ} (hx : D.base.IsRegularSemisimple x)
    (hc : D.base.IsStablyConjugate γ x) {a : SimilitudeRegularFibreChoices D γ}
    (o : SimilitudeRegularFibreMeasures D γ hγ a)
    (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G) :
    ∃ (b : SimilitudeRegularFibreChoices D x) (o' : SimilitudeRegularFibreMeasures D x hx b),
      (o'.HasIntegrableOrbits f φ ↔ o.HasIntegrableOrbits f φ) ∧
        o'.ordinarySum f = o.ordinarySum f ∧ o'.twistedSum φ = o.twistedSum φ := by
  obtain ⟨hν, c, hc⟩ := hc
  have hcL : MulAut.conj (D.ambientExtend c) (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.baseChange x) := by
    rw [D.baseChange_matrixUnit, D.baseChange_matrixUnit, ← hc]
    simp only [MulAut.conj_apply, map_mul, map_inv]
  have hF : ordinaryFibre D γ = ordinaryFibre D x := by
    ext y
    change D.base.IsStablyConjugate γ y ↔ D.base.IsStablyConjugate x y
    constructor
    · rintro ⟨hy, b, hb⟩
      exact ⟨hν.symm.trans hy, b * c⁻¹, (conj_reframe hc b).trans hb⟩
    · rintro ⟨hy, b, hb⟩
      refine ⟨hν.trans hy, b * c, ?_⟩
      rw [map_mul, MulAut.mul_apply, hc, hb]
  have hL : twistedFibre D γ = twistedFibre D x := by
    ext z
    change D.IsNormOf γ z ↔ D.IsNormOf x z
    constructor
    · rintro ⟨hz, b, hb⟩
      exact ⟨hν.symm.trans hz, b * (D.ambientExtend c)⁻¹, (conj_reframe hcL b).trans hb⟩
    · rintro ⟨hz, b, hb⟩
      refine ⟨hν.trans hz, b * D.ambientExtend c, ?_⟩
      rw [map_mul, MulAut.mul_apply, hcL, hb]
  let e := D.base.centralizerConj hγ c hc hν
  let ofF (y : ordinaryFibre D x) : ordinaryFibre D γ := ⟨y.val, hF.symm ▸ y.property⟩
  let ofL (z : twistedFibre D x) : twistedFibre D γ := ⟨z.val, hL.symm ▸ z.property⟩
  let b : SimilitudeRegularFibreChoices D x := {
    ordinary := relabelRepresentatives hF a.ordinary
    twisted := relabelRepresentatives hL a.twisted
    reference := a.reference.map e
    referenceHaar := let := a.referenceHaar; e.isHaarMeasure_map a.reference
    ordinaryFrame y := ⟨(a.ordinaryFrame (ofF y)).val * c⁻¹,
      (conj_reframe hc _).trans (a.ordinaryFrame (ofF y)).property⟩
    twistedFrame z := ⟨(a.twistedFrame (ofL z)).val * (D.ambientExtend c)⁻¹,
      (conj_reframe hcL _).trans (a.twistedFrame (ofL z)).property⟩ }
  have he : Measurable (⇑e) := e.continuous.measurable
  let o' : SimilitudeRegularFibreMeasures D x hx b := by
    refine ⟨relabelMeasures hF o.ordinary, relabelMeasures hL o.twisted, ?_, ?_⟩
    · intro y
      let g := ordinaryFrameEquiv hx b y
      let g₀ := ordinaryFrameEquiv hγ a (ofF y)
      change o.ordinary.centralizer (ofF y) = (a.reference.map e).map g
      rw [o.ordinaryTransport (ofF y)]
      have hg : Measurable (⇑g) := g.continuous.measurable
      apply (map_map_eq_of_comp a.reference he hg ?_).symm
      intro t
      apply Subtype.ext
      apply D.base.matrixUnit_injective
      calc
        D.base.matrixUnit (g (e t)).val =
            MulAut.conj ((a.ordinaryFrame (ofF y)).val * c⁻¹) (D.base.matrixUnit (e t).val) :=
          ordinaryFrameEquiv_matrixUnit hx b y (e t)
        _ = MulAut.conj (a.ordinaryFrame (ofF y)).val (D.base.matrixUnit t.val) :=
          conj_reframe (D.base.centralizerConj_matrixUnit hγ c hc hν t).symm _
        _ = D.base.matrixUnit (g₀ t).val := (ordinaryFrameEquiv_matrixUnit hγ a (ofF y) t).symm
    · intro z
      let g := twistedFrameEquiv hx b z
      let g₀ := twistedFrameEquiv hγ a (ofL z)
      change o.twisted.centralizer (ofL z) = (a.reference.map e).map g
      rw [o.twistedTransport (ofL z)]
      have hg : Measurable (⇑g) := g.continuous.measurable
      apply (map_map_eq_of_comp a.reference he hg ?_).symm
      intro t
      apply Subtype.ext
      apply D.upper.matrixUnit_injective
      have hm : MulAut.conj (D.ambientExtend c) (D.ambientExtend (D.base.matrixUnit t.val)) =
          D.ambientExtend (D.base.matrixUnit (e t).val) := by
        rw [show D.base.matrixUnit (e t).val = MulAut.conj c (D.base.matrixUnit t.val) from
          D.base.centralizerConj_matrixUnit hγ c hc hν t]
        simp only [MulAut.conj_apply, map_mul, map_inv]
      calc
        D.upper.matrixUnit (g (e t)).val =
          MulAut.conj ((a.twistedFrame (ofL z)).val * (D.ambientExtend c)⁻¹)
            (D.ambientExtend (D.base.matrixUnit (e t).val)) :=
          D.twistedCentralizerConj_matrixUnit hx _ (b.twistedFrame z).property z.property.1 (e t)
        _ = MulAut.conj (a.twistedFrame (ofL z)).val (D.ambientExtend (D.base.matrixUnit t.val)) :=
          conj_reframe hm _
        _ = D.upper.matrixUnit (g₀ t).val :=
          (D.twistedCentralizerConj_matrixUnit hγ _ (a.twistedFrame (ofL z)).property
            (ofL z).property.1 t).symm
  exact ⟨b, o', Iff.rfl, rfl, rfl⟩

end

end Langlands.BaseChange.Unitary.SimilitudeRegularFibreChoices
