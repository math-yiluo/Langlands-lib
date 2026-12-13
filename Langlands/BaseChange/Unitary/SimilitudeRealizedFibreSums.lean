import Langlands.BaseChange.Unitary.SimilitudeRealizedCentralizer
import Langlands.BaseChange.Unitary.SimilitudeFibrePullback
import Langlands.BaseChange.Unitary.SimilitudeRegularFibreLimits

/-! # Local orbital sums at the prescribed place -/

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

open Langlands.HarmonicAnalysis (SchwartzBruhat)
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- Use the representatives on scheme points, transporting the ordinary reference
measure back to the centralizer of the matrix point. -/
def realizedFibreChoices
    (x : E.base.G) {mu : Measure P₀}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id P₀)
      (SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x)))
    (r' : SimilitudeFibreRepresentatives θ₀
      (IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x))) :
    SimilitudeRegularFibreChoices E x where
  ordinary := r.pullback (R).base (fun _ => rfl)
    (realized_stablyConjugate_iff D E α β e hα hα' hβ hconj he hact x)
  twisted := r'.pullback (R).upper (R).action
    (realized_stableNorm_iff D E α β e hα hα' hβ hconj he hact x)
  reference := Measure.map ((R).baseCentralizer x).symm (m.centralizer ((R).base x))
  referenceHaar := by
    let := m.centralizerHaar ((R).base x)
    exact ((R).baseCentralizer x).symm.isHaarMeasure_map _
  ordinaryFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩
  twistedFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩

theorem realizedFibreChoices_reference
    (x : E.base.G) {mu : Measure P₀}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id P₀)
      (SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x)))
    (r' : SimilitudeFibreRepresentatives θ₀
      (IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x))) :
    Measure.map ((R).baseCentralizer x) 
      (realizedFibreChoices D E α β e hα hα' hβ hconj he hact x m r r').reference =
        m.centralizer ((R).base x) := by
  let c := (R).baseCentralizer x
  have hc : Measurable (c : _ → _) := c.continuous.measurable
  have hi : Measurable (c.symm : _ → _) := c.symm.continuous.measurable
  change Measure.map c (Measure.map c.symm (m.centralizer ((R).base x))) = _
  rw [Measure.map_map hc hi, show (c : _ → _) ∘ c.symm = _root_.id from funext c.apply_symm_apply,
    Measure.map_id]

/-- The two sums in local scheme coordinates are the two matrix sums for a single
set of choices and compatible orbital measures. -/
theorem realized_fibreSums
    (x : E.base.G) {mu : Measure P₀} {nu : Measure P₁}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (m' : SimilitudeLocalOrbitalMeasures θ₀ nu)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id P₀)
      (SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x)))
    (r' : SimilitudeFibreRepresentatives θ₀
      (IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x)))
    (hx : E.base.IsRegularSemisimple x)
    (hm : Measure.map (R).base E.base.normalizedHaar = mu)
    (hm' : Measure.map (R).upper E.upper.normalizedHaar = nu)
    (ho : ∀ y, SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x) y →
      SimilitudeOrdinaryMeasureTransport (G := G₀) D.v₀ m ((R).base x) y)
    (ht : ∀ u, IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x) u →
      SimilitudeNormMeasureTransport j₀ τ₀ l D.v₀ m m' ((R).base x) u)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G)
    (f' : P₀ → ℂ) (φ' : P₁ → ℂ) (hf : f' ∘ (R).base = ⇑f) (hφ : φ' ∘ (R).upper = ⇑φ) :
    ∃ (a : SimilitudeRegularFibreChoices E x) (o : SimilitudeRegularFibreMeasures E x hx a),
      o.HasIntegrableOrbits f φ ∧ (∑ i, m.value f' (r.point i)) = o.ordinarySum f ∧
        (∑ i, m'.value φ' (r'.point i)) = o.twistedSum φ := by
  obtain ⟨o⟩ := (similitudeRegularFibreNormalization E x hx).1
    (realizedFibreChoices D E α β e hα hα' hβ hconj he hact x m r r')
  have ha := realizedFibreChoices_reference D E α β e hα hα' hβ hconj he hact x m r r'
  refine ⟨_, o, o.hasIntegrableOrbits f φ, ?_, ?_⟩
  · have hc := fun y => realized_ordinaryCentralizer_map D E α β e hα hα' hβ hconj he hact
      o m ha y (ho _ ((realized_stablyConjugate_iff D E α β e hα hα' hβ hconj he hact x _).mpr
        y.property))
    have h := r.sum_eq_pullback (θ := MonoidHom.id E.base.G) (R).base (fun _ => rfl)
      (realized_stablyConjugate_iff D E α β e hα hα' hβ hconj he hact x) o.ordinary m
      continuous_id hm hc f'
    rw [hf] at h
    exact h
  · have hc := fun u => realized_twistedCentralizer_map D E α β e hα hα' hβ hconj he hact
      o m m' ha u (ht _ ((realized_stableNorm_iff D E α β e hα hα' hβ hconj he hact x _).mpr
        u.property))
    have hθ : Continuous θ₀ := (G₁).continuous_affinePointsTarget A₀ (τ₀).asIso.hom
    have h := r'.sum_eq_pullback (θ := E.action.toMonoidHom) (R).upper (R).action
      (realized_stableNorm_iff D E α β e hα hα' hβ hconj he hact x) o.twisted m' hθ hm' hc φ'
    rw [hφ] at h
    exact h

end Langlands.BaseChange.Unitary
