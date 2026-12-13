import Langlands.BaseChange.Unitary.SimilitudeRealizedIntertwiner
import Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof
import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # The prescribed-place centralizer comparisons -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000

open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Global NumberField _root_.Algebra Langlands.TraceFormula MeasureTheory
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open private similitudeCentralizerId from Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private conjugateFrame_eq similitudeCentralizerId_val
  from Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof
open private orderedNorm_eq_iterate from Langlands.BaseChange.Unitary.SimilitudeRealizedIntertwiner

private theorem matrix_transport_of_geometric {S X : Type} [CommRing S] [TopologicalSpace S]
    [Group X] {n : ℕ} (C : SimilitudeModel.{0, 0, 0} S n) [NeZero n] (p : C.G → X)
    (hp : ∀ a b : Bool → C.G, (∃ c, ∀ i, c * p (a i) = p (b i) * c) ↔
      ∃ h : C.H, ∀ i, C.multiplier (a i) = C.multiplier (b i) ∧
        h * C.matrixUnit (a i) = C.matrixUnit (b i) * h)
    {x y t s : C.G} (hx : C.IsRegularSemisimple x) (ht : Commute t x)
    (h : C.H) (hh : MulAut.conj h (C.matrixUnit x) = C.matrixUnit y)
    (c : X) (hc : c⁻¹ * p x * c = p y) (hs : c⁻¹ * p t * c = p s) :
    C.matrixUnit s = MulAut.conj h (C.matrixUnit t) := by
  obtain ⟨b, hb⟩ := (hp (fun i => if i then x else t) (fun i => if i then y else s)).mp
    ⟨c⁻¹, by rintro (_ | _) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | rw [← hs, mul_inv_cancel_right] | rw [← hc, mul_inv_cancel_right]⟩
  have hb₁ : MulAut.conj b (C.matrixUnit x) = C.matrixUnit y :=
    mul_inv_eq_iff_eq_mul.mpr (hb true).2
  have hb₂ : MulAut.conj b (C.matrixUnit t) = C.matrixUnit s :=
    mul_inv_eq_iff_eq_mul.mpr (hb false).2
  have he := conjugateFrame_eq (g := 1) (t := C.matrixUnit t) hb₁ hh (by simp)
    (fun w hw => Commute.units_of_val (C.unitary.commute_of_commute_regular hx hw.units_val
      (ht.map C.matrixUnit).units_val))
  simpa only [inv_one, one_mul, mul_one, hb₂] using he

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "A₀" => CommAlgCat.of k K₀
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "P₀" => PlaceGroupPoints k G₀ (Sum.inr D.v₀)
local notation "P₁" => PlaceGroupPoints k G₁ (Sum.inr D.v₀)
local notation "j₀" => AffineWeil.unit k L G₀
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
local notation "θ₀" => MulEquiv.toMonoidHom (realizedWeilGenerator D)
local notation "lift₀" => geometricPointMap (k := k) (F := K₀) G₀
local notation "lift₁" => geometricPointMap (k := k) (F := K₀) G₁
local notation "diag₀" => affinePointsTarget G₀ j₀ A₀

namespace SimilitudeRealizedLocalComparison

variable {D E} [NeZero n] (Q : SimilitudeRealizedLocalComparison D E)

/-- The ordinary centralizer identified with the stabilizer on scheme points. -/
def baseCentralizer (x : E.base.G) : E.base.centralizer x ≃ₜ*
    twistedCentralizer (MonoidHom.id P₀) (Q.base x) :=
  (similitudeCentralizerId E x).trans
    (twistedCentralizerEquiv Q.base (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) x)

theorem baseCentralizer_val (x : E.base.G) (t : E.base.centralizer x) :
    (Q.baseCentralizer x t).val = Q.base t.val := by
  change Q.base (similitudeCentralizerId E x t).val = _
  rw [similitudeCentralizerId_val]

/-- The twisted centralizer identified with the stabilizer on restricted points. -/
def upperCentralizer (u : E.upper.G) : E.normTwistedCentralizer u ≃ₜ*
    twistedCentralizer θ₀ (Q.upper u) :=
  twistedCentralizerEquiv Q.upper E.action.toMonoidHom θ₀ Q.action u

theorem upperCentralizer_val (u : E.upper.G) (t : E.normTwistedCentralizer u) :
    (Q.upperCentralizer u t).val = Q.upper t.val := rfl

end SimilitudeRealizedLocalComparison

variable
  (α : F ≃+* FiniteCompletion k D.v₀) (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (e : E.extension.L ≃+* (FiniteCompletion k D.v₀ ⊗[k] L))
  (hα : Continuous α) (hα' : Continuous α.symm)
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z))
  (he : ∀ x : F, e (algebraMap F E.extension.L x) =
    algebraMap (FiniteCompletion k D.v₀) (FiniteCompletion k D.v₀ ⊗[k] L) (α x))
variable [NeZero n] (hact : ∀ s : E.extension.L, e (E.generator s) =
  (AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))) (e s))

local notation "R" => similitudeRealizedLocalComparison D E α β e hα hα' hβ hconj he hact
local notation "q₀" => Classical.choose D.quasiSplitAtPrescribed
local notation "hq₀" => And.right (Classical.choose_spec D.quasiSplitAtPrescribed)

theorem realized_baseCentralizer_transport {x y : E.base.G} (hx : E.base.IsRegularSemisimple x)
    (h : E.base.H) (hh : MulAut.conj h (E.base.matrixUnit x) = E.base.matrixUnit y)
    (hm : E.base.multiplier x = E.base.multiplier y)
    (w : twistedCentralizer (MonoidHom.id P₀) ((R).base x) ≃ₜ*
      twistedCentralizer (MonoidHom.id P₀) ((R).base y))
    (c : (G₀).affinePoints (CommAlgCat.of k (AlgebraicClosure K₀)))
    (hc : c⁻¹ * lift₀ ((R).base x) * c = lift₀ ((R).base y))
    (hw : ∀ a, c⁻¹ * lift₀ a.val * c = lift₀ (w a).val) (t : E.base.centralizer x) :
    w ((R).baseCentralizer x t) = (R).baseCentralizer y (E.base.centralizerConj hx h hh hm t) := by
  let r := (R).baseCentralizer y
  let s := r.symm (w ((R).baseCentralizer x t))
  have hs : (R).base s.val = (w ((R).baseCentralizer x t)).val := by
    rw [← (R).baseCentralizer_val y]
    exact congrArg Subtype.val (r.apply_symm_apply _)
  have ht := hw ((R).baseCentralizer x t)
  rw [(R).baseCentralizer_val, ← hs] at ht
  have hu := matrix_transport_of_geometric E.base (fun a => lift₀ ((R).base a))
    (realizedBaseIntertwiner_iff D q₀ E α β hα hα' hβ hconj hq₀) hx
    (show Commute t.val x from Subgroup.mem_centralizer_singleton_iff.mp t.property) h hh c hc ht
  apply r.symm.injective
  change s = r.symm (r _)
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Subtype.ext
  apply E.base.matrixUnit_injective
  rw [E.base.centralizerConj_matrixUnit, hu]


theorem realized_upperCentralizer_transport {x : E.base.G} {u : E.upper.G}
    (hx : E.base.IsRegularSemisimple x) (h : E.upper.H)
    (hh : MulAut.conj h (E.upper.matrixUnit (E.baseChange x)) = E.upper.matrixUnit (E.norm u))
    (hm : E.base.multiplier x = E.scalarNorm (E.upper.multiplier u))
    (w : twistedCentralizer (MonoidHom.id P₀) ((R).base x) ≃ₜ*
      twistedCentralizer θ₀ ((R).upper u))
    (c : (G₁).affinePoints (CommAlgCat.of k (AlgebraicClosure K₀)))
    (hc : c⁻¹ * lift₁ (diag₀ ((R).base x)) * c =
      lift₁ (similitudeOrderedNorm θ₀ l ((R).upper u)))
    (hw : ∀ a, c⁻¹ * lift₁ (diag₀ a.val) * c = lift₁ (w a).val) (t : E.base.centralizer x) :
    w ((R).baseCentralizer x t) = (R).upperCentralizer u (E.twistedCentralizerConj hx h hh hm t) := by
  let r := (R).upperCentralizer u
  let s := r.symm (w ((R).baseCentralizer x t))
  have hs : (R).upper s.val = (w ((R).baseCentralizer x t)).val := by
    rw [← (R).upperCentralizer_val u]
    exact congrArg Subtype.val (r.apply_symm_apply _)
  have ht := hw ((R).baseCentralizer x t)
  have hn := (R).norm u
  rw [orderedNorm_eq_iterate] at hn
  rw [(R).baseCentralizer_val, ← (R).baseChange, ← hs] at ht
  rw [← (R).baseChange, ← hn] at hc
  have ht' : Commute t.val x := Subgroup.mem_centralizer_singleton_iff.mp t.property
  have hu := matrix_transport_of_geometric E.upper (fun a => lift₁ ((R).upper a))
    (realizedUpperIntertwiner_iff D q₀ E α β e hα hα' hβ hconj he hq₀) (E.regular_baseChange hx)
    (ht'.map E.baseChange) h hh c hc ht
  apply r.symm.injective
  change s = r.symm (r _)
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Subtype.ext
  apply E.upper.matrixUnit_injective
  rw [E.twistedCentralizerConj_matrixUnit, hu, E.baseChange_matrixUnit]

attribute [local instance] SimilitudeModel.borelMeasurableSpace SimilitudeModel.borelSpace

private theorem transport_map_square {A B C T : Type} [Group A] [Group B] [Group C] [Group T]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace T]
    [BorelSpace A] [BorelSpace B] [BorelSpace C] [BorelSpace T]
    (a : A ≃ₜ* B) (b : B ≃ₜ* T) (c : A ≃ₜ* C) (d : C ≃ₜ* T)
    (h : ∀ t, b (a t) = d (c t)) (mu : Measure A) (nu : Measure B) (ha : Measure.map a mu = nu) :
    Measure.map d (Measure.map c mu) = Measure.map b nu := by
  have ma : Measurable (a : A → B) := a.continuous.measurable
  have mb : Measurable (b : B → T) := b.continuous.measurable
  have mc : Measurable (c : A → C) := c.continuous.measurable
  have md : Measurable (d : C → T) := d.continuous.measurable
  rw [← ha, Measure.map_map md mc, Measure.map_map mb ma]
  exact congrArg (fun f => Measure.map f mu) (funext fun t => (h t).symm)

/-- The comparison sends every ordinary fibre centralizer measure to the one
specified by geometric measure transport, provided the reference measures agree. -/
theorem realized_ordinaryCentralizer_map {x : E.base.G} {hx : E.base.IsRegularSemisimple x}
    {a : SimilitudeRegularFibreChoices E x} (o : SimilitudeRegularFibreMeasures E x hx a)
    {mu : Measure P₀} (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (ha : Measure.map ((R).baseCentralizer x) a.reference = m.centralizer ((R).base x))
    (y : {y : E.base.G | E.base.IsStablyConjugate x y})
    (hm : SimilitudeOrdinaryMeasureTransport (G := G₀) D.v₀ m ((R).base x) ((R).base y.val)) :
    Measure.map (twistedCentralizerEquiv (R).base (MonoidHom.id _) (MonoidHom.id _)
      (fun _ => rfl) y.val) (o.ordinary.centralizer y) = m.centralizer ((R).base y.val) := by
  obtain ⟨w, c, hc, hw, hmeas⟩ := hm
  rw [o.ordinaryTransport, ← hmeas]
  refine transport_map_square _ w _ _ ?_ _ _ ha
  exact realized_baseCentralizer_transport D E α β e hα hα' hβ hconj he hact hx _
    (a.ordinaryFrame y).property y.property.1 w c hc hw

/-- The comparison sends every twisted fibre centralizer measure to the one
specified by geometric measure transport, with the same ordinary reference. -/
theorem realized_twistedCentralizer_map {x : E.base.G} {hx : E.base.IsRegularSemisimple x}
    {a : SimilitudeRegularFibreChoices E x} (o : SimilitudeRegularFibreMeasures E x hx a)
    {mu : Measure P₀} (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    {nu : Measure P₁} (m' : SimilitudeLocalOrbitalMeasures θ₀ nu)
    (ha : Measure.map ((R).baseCentralizer x) a.reference = m.centralizer ((R).base x))
    (u : {u : E.upper.G | E.IsNormOf x u})
    (hm : SimilitudeNormMeasureTransport j₀ τ₀ l D.v₀ m m' ((R).base x) ((R).upper u.val)) :
    Measure.map ((R).upperCentralizer u.val) (o.twisted.centralizer u) =
      m'.centralizer ((R).upper u.val) := by
  obtain ⟨w, c, hc, hw, hmeas⟩ := hm
  rw [o.twistedTransport, ← hmeas]
  refine transport_map_square _ w _ _ ?_ _ _ ha
  exact realized_upperCentralizer_transport D E α β e hα hα' hβ hconj he hact hx _
    (a.twistedFrame u).property u.property.1 w c hc hw

end Langlands.BaseChange.Unitary
