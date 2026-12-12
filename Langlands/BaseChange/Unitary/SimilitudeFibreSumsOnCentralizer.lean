import Langlands.BaseChange.Unitary.SimilitudeTranslatedFibreMeasures
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedOrbitClosed

/-! # Regular similitude fibre sums along the centralizer -/

open Filter Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory Set Topology

open private ordinaryFrameEquiv ordinaryFrameEquiv_matrixUnit from
  Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Regular semisimplicity is open on the local similitude model. -/
theorem isOpen_regularSemisimple : IsOpen {x : C.G | C.IsRegularSemisimple x} := by
  change IsOpen {x : C.G | ∀ w, ((C.matrixUnit x).val w).charpoly.Separable}
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun w => ?_
  let : T2Space (C.unitary.B w) := (C.unitary.localData w).fieldT2
  exact (Langlands.BaseChange.isOpen_regularSemisimple (F := C.unitary.B w) n).preimage
    ((continuous_apply w).comp (ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit))

end SimilitudeModel

namespace SimilitudeRegularFibreChoices

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

variable {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ)
  {a : SimilitudeRegularFibreChoices D γ} (o : SimilitudeRegularFibreMeasures D γ hγ a)

private theorem eventually_ordinaryFibreTerm (f : SchwartzBruhat D.base.G)
    (i : Fin a.ordinary.count) :
    ∀ᶠ u in 𝓝 (1 : D.base.centralizer γ),
      ∀ (hη : D.base.IsRegularSemisimple (translatedParameter u).val)
        (o' : SimilitudeRegularFibreMeasures D (translatedParameter u).val hη (a.translate hγ u hη)),
        let b := a.translate hγ u hη
        let θ := MonoidHom.id D.base.G
        Integrable (twistedOrbitFunction θ (b.ordinary.rep i).val f)
            (o'.ordinary.quotient (b.ordinary.rep i)) ∧
          twistedOrbitalIntegral θ (b.ordinary.rep i).val (o'.ordinary.quotient (b.ordinary.rep i)) f =
            twistedOrbitalIntegral θ (a.ordinary.rep i).val (o.ordinary.quotient (a.ordinary.rep i)) f := by
  let θ := MonoidHom.id D.base.G
  let y := a.ordinary.rep i
  let g := ordinaryFrameEquiv hγ a y
  let s (t : D.base.centralizer γ) : D.base.G := (g (t ^ D.degree)).val
  have hs : Continuous s :=
    continuous_subtype_val.comp (g.continuous.comp (continuous_id.pow D.degree))
  have hs₀ : s 1 = 1 := by simp [s]
  have hy : D.base.IsRegularSemisimple y.val := by
    change D.base.unitary.IsRegularSemisimple (D.base.matrixUnit y.val)
    rw [← (a.ordinaryFrame y).property]
    exact D.base.unitary.isRegularSemisimple_conj hγ _
  let : LocallyCompactSpace (D.base.centralizer γ) := (D.base.isClosed_centralizer γ).locallyCompactSpace
  let ν := o.ordinary.quotient y
  let := o.ordinary.rightInvariant y
  let : ν.Regular := (o.ordinary.compatible y).regular
  have horbit : IsClosed (range fun x : D.base.G => twistedConj θ x y.val) :=
    D.base.isClosed_conjugacyClass hy
  have hN (x z : D.base.G) : id (twistedConj θ x z) = x⁻¹ * id z * x := rfl
  filter_upwards [D.base.eventually_translatedOrbitalIntegral_eq_of_regularNorm θ continuous_id
    y.val horbit id continuous_id hN hy s hs (fun t => (g (t ^ D.degree)).property) 1 hs₀ ν f] with u hu
  intro hη o'
  let b := a.translate hγ u hη
  let z := b.ordinary.rep i
  have hz : z.val = s u * y.val := by
    apply D.base.matrixUnit_injective
    calc
      _ = MulAut.conj (a.ordinaryFrame y).val (D.base.matrixUnit (translatedParameter u).val) :=
        D.base.stableConjugateInCentralizer_matrixUnit hγ y (a.ordinaryFrame y) (translatedParameter u)
      _ = MulAut.conj (a.ordinaryFrame y).val (D.base.matrixUnit (u ^ D.degree).val) *
          D.base.matrixUnit y.val := by
        change MulAut.conj (a.ordinaryFrame y).val
          (D.base.matrixUnit ((u ^ D.degree).val * γ)) = _
        rw [map_mul, map_mul, (a.ordinaryFrame y).property]
      _ = _ := by
        rw [map_mul]
        exact congrArg (· * D.base.matrixUnit y.val) (ordinaryFrameEquiv_matrixUnit hγ a y _).symm
  have hp : ∃ h : twistedCentralizer θ y.val = twistedCentralizer θ z.val,
      let μ := ν.map (leftQuotientEquivOfEq h)
      Integrable (twistedOrbitFunction θ z.val f) μ ∧
        twistedOrbitalIntegral θ z.val μ f = twistedOrbitalIntegral θ y.val ν f :=
    hz.symm ▸ hu
  obtain ⟨h, hp⟩ := hp
  have hq := translate_ordinaryQuotient o o' i h
  change o'.ordinary.quotient z = ν.map (leftQuotientEquivOfEq h) at hq
  change Integrable (twistedOrbitFunction θ z.val f) (o'.ordinary.quotient z) ∧ _
  rw [hq]
  exact hp

private theorem eventually_twistedFibreTerm (φ : SchwartzBruhat D.upper.G)
    (i : Fin a.twisted.count) :
    ∀ᶠ u in 𝓝 (1 : D.base.centralizer γ),
      ∀ (hη : D.base.IsRegularSemisimple (translatedParameter u).val)
        (o' : SimilitudeRegularFibreMeasures D (translatedParameter u).val hη (a.translate hγ u hη)),
        let b := a.translate hγ u hη
        let θ := D.action.toMonoidHom
        Integrable (twistedOrbitFunction θ (b.twisted.rep i).val φ)
            (o'.twisted.quotient (b.twisted.rep i)) ∧
          twistedOrbitalIntegral θ (b.twisted.rep i).val (o'.twisted.quotient (b.twisted.rep i)) φ =
            twistedOrbitalIntegral θ (a.twisted.rep i).val (o.twisted.quotient (a.twisted.rep i)) φ := by
  let θ := D.action.toMonoidHom
  let y := a.twisted.rep i
  let g := D.twistedCentralizerConj hγ (a.twistedFrame y).val (a.twistedFrame y).property y.property.1
  let s (t : D.base.centralizer γ) : D.upper.G := (g t).val
  have hs : Continuous s := continuous_subtype_val.comp g.continuous
  have hs₀ : s 1 = 1 := by simp [s]
  have hy := D.regular_norm_of_isNormOf hγ y.property
  let : LocallyCompactSpace (D.base.centralizer γ) := (D.base.isClosed_centralizer γ).locallyCompactSpace
  let ν := o.twisted.quotient y
  let := o.twisted.rightInvariant y
  let : ν.Regular := (o.twisted.compatible y).regular
  have horbit : IsClosed (range fun x : D.upper.G => twistedConj θ x y.val) :=
    D.isClosed_twistedOrbit hy
  have hN (x z : D.upper.G) : D.norm (twistedConj θ x z) = x⁻¹ * D.norm z * x :=
    D.norm_twistedConj x z
  filter_upwards [D.upper.eventually_translatedOrbitalIntegral_eq_of_regularNorm θ D.continuous_action
    y.val horbit D.norm D.continuous_norm hN hy s hs (fun t => (g t).property) 1 hs₀ ν φ] with u hu
  intro hη o'
  let b := a.translate hγ u hη
  let z := b.twisted.rep i
  obtain ⟨h, hp⟩ := hu
  have hq := translate_twistedQuotient o o' i h
  change o'.twisted.quotient z = ν.map (leftQuotientEquivOfEq h) at hq
  change Integrable (twistedOrbitFunction θ z.val φ) (o'.twisted.quotient z) ∧ _
  rw [hq]
  exact hp

/-- Near the identity in the base regular centralizer, translating by the
degree power preserves regularity, integrability of both orbital sums, and
the values of both sums for the transported reference measure. -/
theorem eventually_translate_fibreSums (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G) :
    ∀ᶠ u in 𝓝 (1 : D.base.centralizer γ),
      ∃ hη : D.base.IsRegularSemisimple (translatedParameter u).val,
        ∀ o' : SimilitudeRegularFibreMeasures D (translatedParameter u).val hη (a.translate hγ u hη),
          o'.HasIntegrableOrbits f φ ∧ o'.ordinarySum f = o.ordinarySum f ∧
            o'.twistedSum φ = o.twistedSum φ := by
  let η (u : D.base.centralizer γ) := (translatedParameter u).val
  have hη : Continuous η := (continuous_subtype_val.pow D.degree).mul continuous_const
  have h₀ : η 1 ∈ {x : D.base.G | D.base.IsRegularSemisimple x} := by
    change D.base.IsRegularSemisimple ((1 : D.base.centralizer γ).val ^ D.degree * γ)
    simpa using hγ
  have hreg : ∀ᶠ u in 𝓝 (1 : D.base.centralizer γ), D.base.IsRegularSemisimple (η u) :=
    hη.continuousAt.eventually (D.base.isOpen_regularSemisimple.mem_nhds h₀)
  filter_upwards [hreg, eventually_all.mpr (eventually_ordinaryFibreTerm hγ o f),
    eventually_all.mpr (eventually_twistedFibreTerm hγ o φ)] with u hη hF hL
  refine ⟨hη, fun o' => ⟨⟨fun i => (hF i hη o').1, fun i => (hL i hη o').1⟩, ?_, ?_⟩⟩
  · simp only [SimilitudeRegularFibreMeasures.ordinarySum,
      Langlands.Shimura.KottwitzLocal.ConjugacyRepresentatives.signedOrbitalIntegral, one_mul]
    exact Finset.sum_congr rfl fun i _ => (hF i hη o').2
  · simp only [SimilitudeRegularFibreMeasures.twistedSum,
      Langlands.Shimura.KottwitzLocal.ConjugacyRepresentatives.signedOrbitalIntegral, one_mul]
    exact Finset.sum_congr rfl fun i _ => (hL i hη o').2

end SimilitudeRegularFibreChoices

end

end Langlands.BaseChange.Unitary
