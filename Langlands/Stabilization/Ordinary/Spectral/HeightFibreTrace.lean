import Langlands.Stabilization.Ordinary.Spectral.CompactMeasureTrace
import Langlands.Stabilization.Ordinary.Spectral.HeightCoordinates
import Langlands.Stabilization.Ordinary.Spectral.HeightSeparation

/-! Disintegrating the ordinary operator trace by the height of the full test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6400

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals Langlands.FiniteVectors
open scoped CategoryTheory.MonObj Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct

open KernelRank CentralDatum.Level
open private countable from Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
attribute [local instance] countable Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

def translate (g : L.Domain) (y : ∀ v, localKernel L v) : L.Domain := g * (coordinates L y).val

theorem closed_translate (g : L.Domain) : Topology.IsClosedEmbedding (translate L g) :=
  (Homeomorph.mulLeft g).isClosedEmbedding.comp
    ((closed_subgroup L).isClosedEmbedding_subtypeVal.comp (coordinates L).toHomeomorph.isClosedEmbedding)

variable [LocallyOfFiniteType G.X.hom] (dy : ∀ v, Measure (localKernel L v))
    [∀ v, (dy v).IsHaarMeasure]

/-- The translate of product Haar on the joint kernel, viewed on the level domain. -/
def fibreMeasure (g : L.Domain) : Measure L.Domain := (Measure.pi dy).map (translate L g)

theorem finite_fibre (g : L.Domain) : IsFiniteMeasureOnCompacts (fibreMeasure L dy g) where
  lt_top_of_isCompact := by
    have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
    have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
    intro U hU
    unfold fibreMeasure
    rw [Measure.map_apply (closed_translate L g).continuous.measurable hU.measurableSet]
    exact ((closed_translate L g).isCompact_preimage hU).measure_lt_top

attribute [local instance] finite_fibre

/-- A change of representative on the same fibre is a left translation in
the product of the local kernels. -/
theorem fibreMeasure_eq (g h : L.Domain) (e : label L g = label L h) :
    fibreMeasure L dy g = fibreMeasure L dy h := by
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
  let a := offset L g h e
  have he : translate L h = translate L g ∘ (a * ·) := by
    funext y
    change h * (coordinates L y).val = g * (coordinates L (a * y)).val
    rw [map_mul, Subgroup.coe_mul, ← mul_assoc, translate_offset]
  unfold fibreMeasure
  rw [he, ← Measure.map_map (closed_translate L g).continuous.measurable (show Measurable (a * ·) from measurable_const.mul measurable_id),
    (measurePreserving_mul_left (Measure.pi dy) a).map_eq]

theorem left_fibre (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)) (g : L.Domain) :
    LeftInvariant (Factors.subgroup Q) (fibreMeasure L dy g) := by
  intro k
  have hk : joint L k.val = 1 := funext fun v => compact_le L v (Q v).H (Q v).compact (k.property v)
  have he : label L (k.val * g) = label L g := by
    rw [label_eq, map_mul, hk, one_mul]
  refine ⟨measurable_const.mul measurable_id,?_⟩
  refine Eq.trans ?_ (fibreMeasure_eq L dy _ _ he)
  unfold fibreMeasure
  rw [Measure.map_map (show Measurable (k.val * ·) from measurable_const.mul measurable_id) (closed_translate L g).continuous.measurable]
  exact congrArg (fun t => (Measure.pi dy).map t) (funext fun y => (mul_assoc _ _ _).symm)

/-- Character of the full compactly supported kernel restricted to one height. -/
def fibreTrace (π : L.Unitary.{0}) (f : C_c(L.Domain, ℂ)) (g : L.Domain) : ℂ :=
  operatorTrace (π.val.integratedLinear (fibreMeasure L dy g) f)

theorem fibreTrace_eq (π : L.Unitary.{0}) (f : C_c(L.Domain, ℂ)) (g h : L.Domain)
    (he : label L g = label L h) : fibreTrace L dy π f g = fibreTrace L dy π f h := by
  have ht (r t : Measure L.Domain) [IsFiniteMeasureOnCompacts r] [IsFiniteMeasureOnCompacts t]
      (h : r = t) : operatorTrace (π.val.integratedLinear r f) =
        operatorTrace (π.val.integratedLinear t f) := by subst t; rfl
  exact ht _ _ (fibreMeasure_eq L dy g h he)

variable {L} {m : L.Measures} {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}
    (R : Factors.Realization m Q) [MeasurableSpace (Base L)] {ν : Measure (Base L)} [SFinite ν]
    (s : Base L → L.Domain)

include R in
theorem disintegrate (hp : MeasurePreserving (fibres L dy s).point (ν.prod (Measure.pi dy)) m.dg)
    (π : L.Unitary.{0}) (f : C_c(L.Domain, ℂ))
    (hf : IsFiniteVector (left (Factors.subgroup Q)) (f : L.Domain → ℂ)) :
    Integrable (fun x => fibreTrace L dy π f (s x)) ν ∧
      (∫ x, fibreTrace L dy π f (s x) ∂ν) = operatorTrace (π.val.integratedLinear m.dg f) := by
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
  obtain ⟨a,ha⟩ := common_trace (Factors.subgroup Q) f π.val hf (R.admissible π)
  let p : Base L × (∀ v, localKernel L v) → L.Domain := (fibres L dy s).point
  have hi : Integrable (a ∘ p) (ν.prod (Measure.pi dy)) :=
    hp.integrable_comp_of_integrable (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport)
  have he (x) : fibreTrace L dy π f (s x) = ∫ y, (a ∘ p) (x,y) ∂Measure.pi dy := by
    refine (ha _ (left_fibre L dy Q (s x))).trans ?_
    exact integral_map (closed_translate L (s x)).continuous.measurable.aemeasurable
      a.continuous.aestronglyMeasurable
  simp only [he]
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod (a ∘ p) hi).symm.trans ?_
  rw [ha _ (fun k => measurePreserving_mul_left m.dg k.val)]
  refine Eq.trans (integral_map (show Measurable p from hp.measurable).aemeasurable
    (show AEStronglyMeasurable (a : L.Domain → ℂ) ((ν.prod (Measure.pi dy)).map p) from
      a.continuous.aestronglyMeasurable)).symm ?_
  exact congrArg (fun ρ => ∫ g, a g ∂ρ) hp.map_eq

theorem trace_pair (hp : MeasurePreserving (fibres L dy s).point (ν.prod (Measure.pi dy)) m.dg)
    (π : L.Unitary.{0}) (tr : Traceable m π) (i : Factors.Index Q) (b : C_c(L.Domain, ℂ)) :
    let f := outerProduct m (R.level i).kernel b
    Integrable (fun x => fibreTrace L dy π f (s x)) ν ∧
      (∫ x, fibreTrace L dy π f (s x) ∂ν) = ordinaryTrace m π tr ((R.level i).test b) := by
  have := m.lc
  have hf : IsFiniteVector (left (Factors.subgroup Q)) ((R.level i).kernel : L.Domain → ℂ) :=
    finite_product _ (Factors.subgroup Q) (fun v => (Q v).H)
      (fun v => (Factors.outer Q i v : PlaceGroupPoints F G v.val → ℂ))
      (fun k => k.property) (fun v => (Q v).finite (i v))
  dsimp only
  rw [ordinaryTrace_apply, (R.level i).projected]
  exact disintegrate dy R s hp π _ (triple_finite _ _ hf m.dg b (UnitaryOrbit.involution _))

end Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
