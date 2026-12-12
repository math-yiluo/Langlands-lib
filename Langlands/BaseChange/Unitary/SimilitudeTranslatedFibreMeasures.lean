import Langlands.BaseChange.Unitary.SimilitudeRegularFibreTranslationChoices
import Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof

/-! # Quotient measures on translated regular similitude fibres -/

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory Topology

open private ordinaryFrameEquiv twistedFrameEquiv ordinaryFrameEquiv_matrixUnit
  ordinaryCentralizer_closed twistedFibreCentralizer_closed from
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

private theorem quotient_eq_map_of_stabilizer_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H K : Subgroup G} (h : H = K) (hK : IsClosed (K : Set G)) {μ : Measure G}
    {m : Measure H} {m' : Measure K} [hmRight : m.IsMulRightInvariant]
    [hm'Haar : m'.IsHaarMeasure] [hm'Right : m'.IsMulRightInvariant] {ν : Measure (LeftQuotient H)}
    {ν' : Measure (LeftQuotient K)} (hc : IsCompatible H μ m ν)
    (hc' : IsCompatible K μ m' ν') (hm : m' = m.map (subgroupContinuousMulEquivOfEq h)) :
    ν' = ν.map (leftQuotientEquivOfEq h) := by
  let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq h) m
  have ht := isCompatible_of_eq h μ m ν hc
  exact hc'.unique hK (hm.symm ▸ ht)

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  (D.extension.localData i).fieldT2

variable {γ : D.base.G} {hγ : D.base.IsRegularSemisimple γ}
  {a : SimilitudeRegularFibreChoices D γ} (o : SimilitudeRegularFibreMeasures D γ hγ a)
  {u : D.base.centralizer γ} {hη : D.base.IsRegularSemisimple (translatedParameter u).val}
  (o' : SimilitudeRegularFibreMeasures D (translatedParameter u).val hη (a.translate hγ u hη))

/-- At an ordinary representative whose stabilizer is unchanged by translation,
the new normalized quotient measure is the transported original measure. -/
theorem translate_ordinaryQuotient (i : Fin a.ordinary.count)
    (h : let b := a.translate hγ u hη
      twistedCentralizer (MonoidHom.id D.base.G) (a.ordinary.rep i).val =
        twistedCentralizer (MonoidHom.id D.base.G) (b.ordinary.rep i).val) :
    let b := a.translate hγ u hη
    o'.ordinary.quotient (b.ordinary.rep i) =
      (o.ordinary.quotient (a.ordinary.rep i)).map (leftQuotientEquivOfEq h) := by
  let b := a.translate hγ u hη
  let y := a.ordinary.rep i
  let z := b.ordinary.rep i
  let e := subgroupContinuousMulEquivOfEq (translatedParameter_centralizer hγ u hη)
  let k := subgroupContinuousMulEquivOfEq h
  let g := ordinaryFrameEquiv hγ a y
  let g' := ordinaryFrameEquiv hη b z
  let := o.ordinary.rightInvariant y
  let := o'.ordinary.rightInvariant z
  let := o'.ordinary.haar z
  change o'.ordinary.quotient z = (o.ordinary.quotient y).map (leftQuotientEquivOfEq h)
  refine quotient_eq_map_of_stabilizer_eq h (ordinaryCentralizer_closed z.val)
    (o.ordinary.compatible y) (o'.ordinary.compatible z) ?_
  have hframe : (fun t => g' (e t)) = fun t => k (g t) := by
    funext t
    apply Subtype.ext
    apply D.base.matrixUnit_injective
    change D.base.matrixUnit (ordinaryFrameEquiv hη b z (e t)).val =
      D.base.matrixUnit (subgroupContinuousMulEquivOfEq h (g t)).val
    rw [subgroupContinuousMulEquivOfEq_coe, ordinaryFrameEquiv_matrixUnit,
      show D.base.matrixUnit (g t).val =
        MulAut.conj (a.ordinaryFrame y).val (D.base.matrixUnit t.val) from
          ordinaryFrameEquiv_matrixUnit hγ a y t]
    rw [show (b.ordinaryFrame z).val = (a.ordinaryFrame y).val from
      a.translate_ordinaryFrame hγ u hη i]
    rfl
  rw [o.ordinaryTransport y, o'.ordinaryTransport z]
  change (a.reference.map e).map g' = (a.reference.map g).map k
  have hg' : Measurable (⇑g') := g'.continuous.measurable
  have he : Measurable (⇑e) := e.continuous.measurable
  have hk : Measurable (⇑k) := k.continuous.measurable
  have hg : Measurable (⇑g) := g.continuous.measurable
  calc
    _ = a.reference.map (fun t => g' (e t)) := Measure.map_map hg' he
    _ = a.reference.map (fun t => k (g t)) := congrArg (fun f => a.reference.map f) hframe
    _ = _ := (Measure.map_map hk hg).symm

/-- At a twisted representative whose stabilizer is unchanged by translation,
the new normalized quotient measure is the transported original measure. -/
theorem translate_twistedQuotient (i : Fin a.twisted.count)
    (h : let b := a.translate hγ u hη
      D.normTwistedCentralizer (a.twisted.rep i).val =
        D.normTwistedCentralizer (b.twisted.rep i).val) :
    let b := a.translate hγ u hη
    o'.twisted.quotient (b.twisted.rep i) =
      (o.twisted.quotient (a.twisted.rep i)).map (leftQuotientEquivOfEq h) := by
  let b := a.translate hγ u hη
  let y := a.twisted.rep i
  let z := b.twisted.rep i
  let e := subgroupContinuousMulEquivOfEq (translatedParameter_centralizer hγ u hη)
  let k := subgroupContinuousMulEquivOfEq h
  let g := twistedFrameEquiv hγ a y
  let g' := twistedFrameEquiv hη b z
  change o'.twisted.quotient z = (o.twisted.quotient y).map (leftQuotientEquivOfEq h)
  refine quotient_eq_map_of_stabilizer_eq (m := o.twisted.centralizer y)
    (m' := o'.twisted.centralizer z) (hmRight := o.twisted.rightInvariant y)
    (hm'Haar := o'.twisted.haar z) (hm'Right := o'.twisted.rightInvariant z)
    h (twistedFibreCentralizer_closed hη b z)
    (o.twisted.compatible y) (o'.twisted.compatible z) ?_
  have hframe : (fun t => g' (e t)) = fun t => k (g t) := by
    funext t
    apply Subtype.ext
    apply D.upper.matrixUnit_injective
    change D.upper.matrixUnit (g' (e t)).val = D.upper.matrixUnit (g t).val
    calc
      _ = MulAut.conj (b.twistedFrame z).val (D.ambientExtend (D.base.matrixUnit (e t).val)) :=
        D.twistedCentralizerConj_matrixUnit hη _ (b.twistedFrame z).property z.property.1 (e t)
      _ = MulAut.conj (a.twistedFrame y).val (D.ambientExtend (D.base.matrixUnit t.val)) := by
        rw [show (b.twistedFrame z).val = (a.twistedFrame y).val from
          a.translate_twistedFrame hγ u hη i]
        rfl
      _ = _ := (D.twistedCentralizerConj_matrixUnit hγ _ (a.twistedFrame y).property y.property.1 t).symm
  rw [o.twistedTransport y, o'.twistedTransport z]
  change (a.reference.map e).map g' = (a.reference.map g).map k
  have hg' : Measurable (⇑g') := g'.continuous.measurable
  have he : Measurable (⇑e) := e.continuous.measurable
  have hk : Measurable (⇑k) := k.continuous.measurable
  have hg : Measurable (⇑g) := g.continuous.measurable
  calc
    _ = a.reference.map (fun t => g' (e t)) := Measure.map_map hg' he
    _ = a.reference.map (fun t => k (g t)) := congrArg (fun f => a.reference.map f) hframe
    _ = _ := (Measure.map_map hk hg).symm

end

end Langlands.BaseChange.Unitary.SimilitudeRegularFibreChoices
