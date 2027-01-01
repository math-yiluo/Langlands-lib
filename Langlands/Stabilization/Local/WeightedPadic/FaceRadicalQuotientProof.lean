import Langlands.Stabilization.Local.WeightedPadic.FaceRadicalQuotient
import Langlands.Stabilization.Local.WeightedPadic.CompositeRadicalProof
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Group.OpenHomLeftQuotient

/-! # Projecting the radical quotient to a Levi face -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer StandardChart QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open private Langlands.Stabilization.Local.WeightedPadic.CompositeRadical.left_mul from
  Langlands.Stabilization.Local.WeightedPadic.CompositeRadicalProof

namespace FaceRadicalQuotient

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {L : SourceLevi X M} {P P' : SourceLevi X N} {Q Q' : SourceLevi M N}

private theorem projection (hc : SameComposite P L Q) (hc' : SameComposite P' L Q')
    (hr : RadicalProduct P L Q) (hr' : RadicalProduct P' L Q') :
    ∃ p : P'.L.chart.U →* Q'.L.chart.U, Continuous p ∧ IsOpenMap p ∧
      P.L.chart.U.subgroupOf P'.L.chart.U = (Q.L.chart.U.subgroupOf Q'.L.chart.U).comap p ∧
      ∀ v : Q'.L.chart.U, ∃ w : P'.L.chart.U, w.val = L.L.chart.i v.val ∧ p w = v := by
  obtain ⟨a, ha, -⟩ := (compositeRadical hc hr).1
  obtain ⟨b, hb, -⟩ := (compositeRadical hc' hr').1
  let p : P'.L.chart.U →* Q'.L.chart.U :=
    { toFun := fun x => (b.symm x).1
      map_one' := by
        have he : b (1,1) = 1 := Subtype.ext (by rw [hb, Subgroup.coe_one, map_one, one_mul]; rfl)
        rw [← he, b.symm_apply_apply]
      map_mul' := by
        intro x y
        obtain ⟨⟨v,u⟩, rfl⟩ := b.surjective x
        obtain ⟨z, rfl⟩ := b.surjective y
        rw [Langlands.Stabilization.Local.WeightedPadic.CompositeRadical.left_mul b hb,
          b.symm_apply_apply, b.symm_apply_apply] }
  refine ⟨p, continuous_fst.comp b.symm.continuous, isOpenMap_fst.comp b.symm.isOpenMap, ?_, ?_⟩
  · apply Subgroup.ext
    intro w
    obtain ⟨⟨v,u⟩, rfl⟩ := b.surjective w
    change (b (v,u)).val ∈ P.L.chart.U ↔ (b.symm (b (v,u))).1.val ∈ Q.L.chart.U
    rw [b.symm_apply_apply]
    constructor
    · intro h
      obtain ⟨⟨v',u'⟩, he⟩ := a.surjective ⟨_, h⟩
      have eq := congrArg Subtype.val he
      change (a (v',u')).val = (b (v,u)).val at eq
      rw [ha, hb] at eq
      have e : (v'.val,u') = (v.val,u) := (embedding L).injective eq
      change v.val ∈ Q.L.chart.U
      rw [← show v'.val = v.val from congrArg Prod.fst e]
      exact v'.property
    · intro h
      rw [show (b (v,u)).val = (a (⟨v.val,h⟩, u)).val by rw [hb, ha]]
      exact Subtype.property _
  · intro v
    refine ⟨b (v,1), by rw [hb, Subgroup.coe_one, mul_one], ?_⟩
    change (b.symm (b (v,1))).1 = v
    rw [b.symm_apply_apply]

set_option maxHeartbeats 800000 in
private theorem measure (p : P'.L.chart.U →* Q'.L.chart.U) (hp : Function.Surjective p)
    (j : RadQuotient P P' ≃ₜ RadQuotient Q Q')
    (hj : ∀ x, j (leftQuotientMap _ x) = leftQuotientMap _ (p x))
    (m : RadicalMeasure P P') (n : RadicalMeasure Q Q') :
    ∃ c : ℝ, 0 < c ∧ m.ν.map j = ENNReal.ofReal c • n.ν := by
  let H := P.L.chart.U.subgroupOf P'.L.chart.U
  let D := Q.L.chart.U.subgroupOf Q'.L.chart.U
  have hinv (v : Q'.L.chart.U) : MeasurePreserving (rightTranslate D v) (m.ν.map j) (m.ν.map j) := by
    obtain ⟨w, rfl⟩ := hp v
    have he : rightTranslate D (p w) ∘ j = j ∘ rightTranslate H w := by
      funext x
      induction x using Quotient.inductionOn with
      | h x =>
        change rightTranslate D (p w) (j (leftQuotientMap _ x)) = j (leftQuotientMap _ (x * w))
        rw [hj, hj, map_mul]
        rfl
    refine ⟨(rightTranslate D (p w)).measurable, ?_⟩
    rw [Measure.map_map (rightTranslate D (p w)).measurable j.measurable, he,
      ← Measure.map_map j.measurable (rightTranslate H w).measurable,
      (m.compat.right_invariant w).map_eq]
  let : LocallyCompactSpace Q'.L.chart.U := Q'.L.chart.closed.locallyCompactSpace
  let : LocallyCompactSpace D := n.closed.locallyCompactSpace
  let : SecondCountableTopology Q'.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology D := IsEmbedding.subtypeVal.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace D := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : n.dh.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : m.ν.Regular := m.compat.regular
  have : (m.ν.map j).Regular := Measure.Regular.map j
  have : n.ν.Regular := n.compat.regular
  exact exists_pos_smul_eq_of_rightInvariant_quotient D n.closed n.dh _ _
    ((Measure.map_ne_zero_iff j.measurable.aemeasurable).mpr m.compat.nonzero)
    n.compat.nonzero hinv n.compat.right_invariant

end FaceRadicalQuotient

/-- The face projection carries the composite quotient measure to the inner one up to scale. -/
theorem faceRadicalQuotient : FaceRadicalQuotientStatement := by
  intro F _ _ _ _ X M N L P P' Q Q' hc hc' hr hr' m n
  obtain ⟨p, hp, ho, he, hs⟩ := FaceRadicalQuotient.projection hc hc' hr hr'
  have surj : Function.Surjective p := fun v => (hs v).imp fun _ h => h.2
  let j := leftQuotientHomeomorphOfOpenHom p _ _ he hp ho (by
    intro v
    obtain ⟨w, rfl⟩ := surj v
    exact ⟨w, by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩)
  have hj (x) : j (leftQuotientMap _ x) = leftQuotientMap _ (p x) := rfl
  refine ⟨j, ?_, FaceRadicalQuotient.measure p surj j hj m n⟩
  intro v
  obtain ⟨w, hw, hw'⟩ := hs v
  exact ⟨w, hw, by rw [hj, hw']⟩

end Langlands.Stabilization.Local.WeightedPadic
