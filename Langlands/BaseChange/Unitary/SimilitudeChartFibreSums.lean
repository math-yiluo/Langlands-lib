import Langlands.BaseChange.Unitary.SimilitudeRealizedFibreSums
import Langlands.BaseChange.Unitary.SimilitudeFieldRealization
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitFundamentalLemmaProof

/-! # Orbital sums for a specified geometric comparison -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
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
local notation "lift₀" => geometricPointMap (k := k) (F := K₀) G₀
local notation "lift₁" => geometricPointMap (k := k) (F := K₀) G₁
local notation "diag₀" => affinePointsTarget G₀ j₀ A₀

open private stable_of_intertwiners orderedNorm_eq_iterate matrixNorm_iff
  from Langlands.BaseChange.Unitary.SimilitudeRealizedIntertwiner
open private matrix_transport_of_geometric transport_map_square
  from Langlands.BaseChange.Unitary.SimilitudeRealizedCentralizer

variable [NeZero n]

/-- A local comparison detecting simultaneous geometric intertwining in both groups. -/
structure SimilitudeChartComparison where
  localEquiv : SimilitudeRealizedLocalComparison D E
  baseIff {I : Type} (x y : I → E.base.G) :
    (∃ c, ∀ i, c * lift₀ (localEquiv.base (x i)) = lift₀ (localEquiv.base (y i)) * c) ↔
    ∃ h : E.base.H, ∀ i, E.base.multiplier (x i) = E.base.multiplier (y i) ∧
      h * E.base.matrixUnit (x i) = E.base.matrixUnit (y i) * h
  upperIff {I : Type} (x y : I → E.upper.G) :
    (∃ c, ∀ i, c * lift₁ (localEquiv.upper (x i)) = lift₁ (localEquiv.upper (y i)) * c) ↔
    ∃ h : E.upper.H, ∀ i, E.upper.multiplier (x i) = E.upper.multiplier (y i) ∧
      h * E.upper.matrixUnit (x i) = E.upper.matrixUnit (y i) * h


/-- Realize a comparison using the specified adjoint chart. -/
def SimilitudeRealizationCharts.atChart (C : SimilitudeRealizationCharts D E)
    (q : LocalAlgebra k B D.v₀ ≃ₐ[FiniteCompletion k D.v₀] Matrix (Fin n) (Fin n) (LocalCenter k M D.v₀))
    (hq : ∀ x, q (localInvolution D.involution D.v₀ x) =
      maxWittAdjoint (localConjugation k M D.v₀) n (q x)) : SimilitudeChartComparison D E where
  localEquiv := {
    base := realizedBaseGroupComparison D E C.α C.β C.continuous C.continuous_symm C.scalar C.conjugation q hq
    upper := realizedUpperGroupComparison D E C.α C.β C.e C.continuous C.continuous_symm C.scalar
      C.conjugation C.upperScalar q hq
    baseChange := realizedUpperGroupComparison_baseChange D q E C.α C.β C.e C.continuous
      C.continuous_symm C.scalar C.conjugation C.upperScalar hq
    action := realizedUpperGroupComparison_action D q E C.α C.β C.e C.continuous
      C.continuous_symm C.scalar C.conjugation C.upperScalar hq C.generator
    degree := E.cyclic.2.1.symm.trans ((Algebra.finrank_eq_of_equiv_equiv C.α C.e
      (RingHom.ext fun x => (C.upperScalar x).symm)).trans
      (Module.finrank_baseChange.trans D.cyclic.2.1)) }
  baseIff := realizedBaseIntertwiner_iff D q E C.α C.β C.continuous C.continuous_symm C.scalar
    C.conjugation hq
  upperIff := realizedUpperIntertwiner_iff D q E C.α C.β C.e C.continuous C.continuous_symm C.scalar
    C.conjugation C.upperScalar hq

namespace SimilitudeChartComparison
variable {D E} (C : SimilitudeChartComparison D E)
local notation "R" => C.localEquiv

/-- The prescribed ordinary fibre is exactly the matrix stable fibre. -/
theorem stablyConjugate_iff (x y : E.base.G) :
    SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x) ((R).base y) ↔
      E.base.IsStablyConjugate x y :=
  stable_of_intertwiners E.base _ _ x y (C.baseIff
    (fun _ : Unit => x) (fun _ => y))

/-- The prescribed upper fibre of a geometric conjugacy class is the upper matrix stable fibre. -/
theorem upper_stablyConjugate_iff (x y : E.upper.G) :
    SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₁) ((R).upper x) ((R).upper y) ↔
      E.upper.IsStablyConjugate x y :=
  stable_of_intertwiners E.upper _ _ x y (C.upperIff
    (fun _ : Unit => x) (fun _ => y))

open Langlands.TraceFormula.AdelicGroupAutomorphism in
/-- Geometric stable norm and the matrix norm predicate agree under the realization. -/
theorem stableNorm_iff (x : E.base.G) (u : E.upper.G) :
    IsSimilitudeStableNorm (k := k) (F := K₀) (AffineWeil.unit k L G₀)
      (unitGaloisAut k L G₀ D.generator) l ((R).base x) ((R).upper u) ↔ E.IsNormOf x u := by
  have hn := (R).norm u
  rw [orderedNorm_eq_iterate] at hn
  change SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₁)
    (similitudeOrderedNorm (realizedWeilGenerator D).toMonoidHom l ((R).upper u))
    ((G₀).affinePointsTarget (AffineWeil.unit k L G₀) A₀ ((R).base x)) ↔ _
  rw [← hn, ← (R).baseChange, upper_stablyConjugate_iff, matrixNorm_iff]

theorem baseCentralizer_transport {x y : E.base.G} (hx : E.base.IsRegularSemisimple x)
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
    (C.baseIff) hx
    (show Commute t.val x from Subgroup.mem_centralizer_singleton_iff.mp t.property) h hh c hc ht
  apply r.symm.injective
  change s = r.symm (r _)
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Subtype.ext
  apply E.base.matrixUnit_injective
  rw [E.base.centralizerConj_matrixUnit, hu]


theorem upperCentralizer_transport {x : E.base.G} {u : E.upper.G}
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
    (C.upperIff) (E.regular_baseChange hx)
    (ht'.map E.baseChange) h hh c hc ht
  apply r.symm.injective
  change s = r.symm (r _)
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Subtype.ext
  apply E.upper.matrixUnit_injective
  rw [E.twistedCentralizerConj_matrixUnit, hu, E.baseChange_matrixUnit]

attribute [local instance] SimilitudeModel.borelMeasurableSpace SimilitudeModel.borelSpace

/-- The comparison sends every ordinary fibre centralizer measure to the one
specified by geometric measure transport, provided the reference measures agree. -/
theorem ordinaryCentralizer_map {x : E.base.G} {hx : E.base.IsRegularSemisimple x}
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
  exact baseCentralizer_transport C hx _
    (a.ordinaryFrame y).property y.property.1 w c hc hw

/-- The comparison sends every twisted fibre centralizer measure to the one
specified by geometric measure transport, with the same ordinary reference. -/
theorem twistedCentralizer_map {x : E.base.G} {hx : E.base.IsRegularSemisimple x}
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
  exact upperCentralizer_transport C hx _
    (a.twistedFrame u).property u.property.1 w c hc hw

open Langlands.HarmonicAnalysis (SchwartzBruhat)
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- Use the representatives on scheme points, transporting the ordinary reference
measure back to the centralizer of the matrix point. -/
def fibreChoices
    (x : E.base.G) {mu : Measure P₀}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id P₀)
      (SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x)))
    (r' : SimilitudeFibreRepresentatives θ₀
      (IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x))) :
    SimilitudeRegularFibreChoices E x where
  ordinary := r.pullback (R).base (fun _ => rfl)
    (stablyConjugate_iff C x)
  twisted := r'.pullback (R).upper (R).action
    (stableNorm_iff C x)
  reference := Measure.map ((R).baseCentralizer x).symm (m.centralizer ((R).base x))
  referenceHaar := by
    let := m.centralizerHaar ((R).base x)
    exact ((R).baseCentralizer x).symm.isHaarMeasure_map _
  ordinaryFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩
  twistedFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩

theorem fibreChoices_reference
    (x : E.base.G) {mu : Measure P₀}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id P₀) mu)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id P₀)
      (SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x)))
    (r' : SimilitudeFibreRepresentatives θ₀
      (IsSimilitudeStableNorm (k := k) (F := K₀) j₀ τ₀ l ((R).base x))) :
    Measure.map ((R).baseCentralizer x)
      (fibreChoices C x m r r').reference =
        m.centralizer ((R).base x) := by
  let c := (R).baseCentralizer x
  have hc : Measurable (c : _ → _) := c.continuous.measurable
  have hi : Measurable (c.symm : _ → _) := c.symm.continuous.measurable
  change Measure.map c (Measure.map c.symm (m.centralizer ((R).base x))) = _
  rw [Measure.map_map hc hi, show (c : _ → _) ∘ c.symm = _root_.id from funext c.apply_symm_apply,
    Measure.map_id]

/-- The two sums in local scheme coordinates are the two matrix sums for a single
set of choices and compatible orbital measures. -/
theorem fibreSums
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
    (fibreChoices C x m r r')
  have ha := fibreChoices_reference C x m r r'
  refine ⟨_, o, o.hasIntegrableOrbits f φ, ?_, ?_⟩
  · have hc := fun y => ordinaryCentralizer_map C
      o m ha y (ho _ ((stablyConjugate_iff C x _).mpr
        y.property))
    have h := r.sum_eq_pullback (θ := MonoidHom.id E.base.G) (R).base (fun _ => rfl)
      (stablyConjugate_iff C x) o.ordinary m
      continuous_id hm hc f'
    rw [hf] at h
    exact h
  · have hc := fun u => twistedCentralizer_map C
      o m m' ha u (ht _ ((stableNorm_iff C x _).mpr
        u.property))
    have hθ : Continuous θ₀ := (G₁).continuous_affinePointsTarget A₀ (τ₀).asIso.hom
    have h := r'.sum_eq_pullback (θ := E.action.toMonoidHom) (R).upper (R).action
      (stableNorm_iff C x) o.twisted m' hθ hm' hc φ'
    rw [hφ] at h
    exact h

/-- The two sums agree when the functions in the specified chart are spherical units. -/
theorem unitSums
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
    (f : P₀ → ℂ) (φ : P₁ → ℂ) (hf : f ∘ (R).base = ⇑E.base.sphericalUnit)
    (hφ : φ ∘ (R).upper = ⇑E.upper.sphericalUnit) :
    (∑ i, m.value f (r.point i)) = ∑ i, m'.value φ (r'.point i) := by
  obtain ⟨a, o, _, h₁, h₂⟩ := C.fibreSums x m m' r r' hx hm hm' ho ht
    E.base.sphericalUnit E.upper.sphericalUnit f φ hf hφ
  rw [h₁, h₂]
  have h := (unramifiedSimilitudeRegularUnitFundamentalLemma E x hx).2.2
    a.ordinary a.twisted a.reference a.referenceHaar a.ordinaryFrame a.twistedFrame
  exact (h.2 o.ordinary o.twisted ⟨o.ordinaryTransport, o.twistedTransport⟩).2.2

end SimilitudeChartComparison
end Langlands.BaseChange.Unitary
