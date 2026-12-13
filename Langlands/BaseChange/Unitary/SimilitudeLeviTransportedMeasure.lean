import Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof

/-! # Ambient images of transported centralizer measures -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open MeasureTheory Topology Langlands.TraceFormula Langlands.GeneralLinear
open private ordinaryFibre twistedFibre similitudeCentralizerId from
  Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private similitudeCentralizerId_val from
  Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : E.extension.I) : T2Space (E.extension.B i) :=
  (E.extension.localData i).fieldT2

variable {x : E.base.G} (hx : E.base.IsRegularSemisimple x) (ρ : Measure (E.base.centralizer x))

/-- The ambient image of an ordinary centralizer measure transported from `ρ`. -/
def OrdinaryTransported (y : E.base.G) (κ : Measure E.base.G) : Prop :=
  ∃ (g : E.base.H) (hg : MulAut.conj g (E.base.matrixUnit x) = E.base.matrixUnit y)
    (hs : E.base.multiplier x = E.base.multiplier y),
    κ = ρ.map (fun b => (E.base.centralizerConj hx g hg hs b).val)

/-- The ambient image of a twisted centralizer measure transported from `ρ`. -/
def TwistedTransported (y : E.upper.G) (κ : Measure E.upper.G) : Prop :=
  ∃ (g : E.upper.H) (hg : MulAut.conj g (E.upper.matrixUnit (E.baseChange x)) =
      E.upper.matrixUnit (E.norm y))
    (hs : E.base.multiplier x = E.scalarNorm (E.upper.multiplier y)),
    κ = ρ.map (fun b => (E.twistedCentralizerConj hx g hg hs b).val)

variable {a : SimilitudeRegularFibreChoices E x} (o : SimilitudeRegularFibreMeasures E x hx a)

theorem ordinaryTransported_fibre (y : ordinaryFibre E x) :
    E.OrdinaryTransported hx a.reference y.val ((o.ordinary.centralizer y).map Subtype.val) := by
  let e := (E.base.centralizerConj hx (a.ordinaryFrame y).val (a.ordinaryFrame y).property
    y.property.1).trans (similitudeCentralizerId E y.val)
  refine ⟨(a.ordinaryFrame y).val, (a.ordinaryFrame y).property, y.property.1, ?_⟩
  rw [o.ordinaryTransport]
  refine Eq.trans (Measure.map_map measurable_subtype_coe (show Measurable (⇑e) from e.continuous.measurable)) ?_
  exact congrArg (fun f => a.reference.map f) (funext fun b => similitudeCentralizerId_val _ _)

theorem twistedTransported_fibre (y : twistedFibre E x) :
    E.TwistedTransported hx a.reference y.val ((o.twisted.centralizer y).map Subtype.val) := by
  let e := E.twistedCentralizerConj hx (a.twistedFrame y).val (a.twistedFrame y).property y.property.1
  refine ⟨(a.twistedFrame y).val, (a.twistedFrame y).property, y.property.1, ?_⟩
  rw [o.twistedTransport]
  exact Measure.map_map measurable_subtype_coe (show Measurable (⇑e) from e.continuous.measurable)

variable (P : StandardLeviShape E.base.unitary)

theorem ordinaryTransported_levi (y : ordinaryFibre E x)
    {z : E.base.standardLevi P} {κ : Measure (E.base.standardLevi P)}
    (hy : y.val = z.val) (hk : κ.map Subtype.val = (o.ordinary.centralizer y).map Subtype.val) :
    E.OrdinaryTransported hx a.reference z.val (κ.map Subtype.val) := by
  rw [← hy, hk]
  exact E.ordinaryTransported_fibre hx o y

theorem twistedTransported_levi (y : twistedFibre E x)
    {z : E.upper.standardLevi (E.upperLeviShape P)} {κ : Measure (E.upper.standardLevi (E.upperLeviShape P))}
    (hy : y.val = z.val) (hk : κ.map Subtype.val = (o.twisted.centralizer y).map Subtype.val) :
    E.TwistedTransported hx a.reference z.val (κ.map Subtype.val) := by
  rw [← hy, hk]
  exact E.twistedTransported_fibre hx o y

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
