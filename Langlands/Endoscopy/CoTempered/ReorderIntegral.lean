import Langlands.Endoscopy.CoTempered.SortedRefinement
import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily
import Langlands.Endoscopy.GenericIntertwining.SameLevi

/-! # Transport of the standard integral to the reordering arrow -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory Plancherel
open Plancherel.StandardIntertwining HarmonicAnalysis.SmoothWeakIntegral

universe u g r i o
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G}

/-- A convergent standard integral on the literal common Levi. Its quotient
is the one for the pair of radicals before conjugating the second parabolic. -/
structure StandardIntegral (w : Lift D E) (π : SmoothRep.{0,g,r} ℂ D.M) where
  source : IsUnimodularModulus D.N D.closed
  target : IsUnimodularModulus w.pullback.N w.pullback.closed
  [measurable : MeasurableSpace (QuotientSpace (U := D.N) w.pullback.N)]
  [borel : BorelSpace (QuotientSpace (U := D.N) w.pullback.N)]
  ν : Measure (QuotientSpace (U := D.N) w.pullback.N)
  [finite : IsLocallyFiniteMeasure ν]
  [positive : ν.IsOpenPosMeasure]
  op : ((DynamicNormalization.leviTwistedInductionFunctor D.split D.closed).obj π).representation.IntertwiningMap
    ((DynamicNormalization.leviTwistedInductionFunctor w.pullback.split w.pullback.closed).obj π).representation
  integral : ∀ f, StandardIntertwining.HasIntegral D.split D.closed w.pullback.N π ν f
    (Induction.eval w.pullback.P
      (leviInflatedInducingRepresentation w.pullback.split w.pullback.closed π) (op f))

namespace StandardIntegral
variable {w : Lift D E} {π : SmoothRep.{0,g,r} ℂ D.M} (J : StandardIntegral w π)

/-- Put the half-modulus on the full parabolic at both ends. -/
def sameLevi : (D.ind π.representation).IntertwiningMap
    (w.pullback.toParabolic.ind π.representation) :=
  (normalizedInductionLeviEquiv w.pullback.split w.pullback.closed J.target π).symm.toIntertwiningMap.comp
    (J.op.comp (normalizedInductionLeviEquiv D.split D.closed J.source π).toIntertwiningMap)

def weyl : (D.ind π.representation).IntertwiningMap (E.ind (w.act π.representation)) :=
  (w.transports_pullback.conjugator.left π.representation).toIntertwiningMap.comp J.sameLevi

/-- This homeomorphism starts with the actual common-Levi quotient. -/
def chart (w : Lift D E) : QuotientSpace (U := D.N) w.pullback.N ≃ₜ w.domain :=
  ambientEquivQuotient (Continuous.innerConjugationEquiv w.rep) (by
    intro x
    change x ∈ D.N ↔ w.rep⁻¹ * (w.rep * x * w.rep⁻¹) * w.rep⁻¹⁻¹ ∈ D.N
    rw [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right])
    w.transports_pullback.radical

omit [LocallyCompactSpace G] in
theorem chart_mk (w : Lift D E) (x : w.pullback.N) :
    chart w (Quotient.mk _ x) = Quotient.mk _
      (⟨w.rep * (x : G) * w.rep⁻¹, (w.transports_pullback.radical x).mp x.property⟩ : E.N) := rfl

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

def measure : Measure w.domain :=
  let := J.measurable
  J.ν.map (chart w)

instance measure_positive : J.measure.IsOpenPosMeasure := by
  let := J.measurable
  let := J.borel
  let := J.positive
  exact (chart w).continuous.isOpenPosMeasure_map (chart w).surjective

instance measure_finite : IsLocallyFiniteMeasure J.measure := by
  let := J.measurable
  let := J.borel
  let := J.finite
  constructor
  intro y
  obtain ⟨s, hs, ho, hμ⟩ := J.ν.exists_isOpen_measure_lt_top ((chart w).symm y)
  refine ⟨(chart w).symm ⁻¹' s, (ho.preimage (chart w).symm.continuous).mem_nhds hs, ?_⟩
  rw [measure, Measure.map_apply (chart w).measurable
    (ho.preimage (chart w).symm.continuous).measurableSet]
  have he : chart w ⁻¹' ((chart w).symm ⁻¹' s) = s := by
    ext x
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  rw [he]
  exact hμ

theorem realizes : w.Realizes π.representation J.measure J.weyl := by
  let := J.measurable
  let := J.borel
  intro f g
  let v := normalizedInductionLeviEquiv D.split D.closed J.source π f
  let H := integrand D.split D.closed w.pullback.N π (w.rep⁻¹ * g) v
  refine ⟨fun y => H ((chart w).symm y), ?_, ?_⟩
  · intro y
    let z : w.pullback.N := ⟨w.rep⁻¹ * (y : G) * w.rep, by
      apply (w.transports_pullback.radical _).mpr
      simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using y.property⟩
    have hy : chart w (Quotient.mk _ z) = Quotient.mk _ y := by
      rw [chart_mk]
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      change w.rep * (w.rep⁻¹ * (y : G) * w.rep) * w.rep⁻¹ = (y : G)
      group
    dsimp only
    rw [← hy, Homeomorph.symm_apply_apply]
    change D.eval π.representation f ((w.rep⁻¹ * (y : G) * w.rep) * (w.rep⁻¹ * g)) = _
    congr 1
    group
  · apply (hasIntegral_map_equiv_iff (ρ := π.representation) (chart w).toMeasurableEquiv
      J.ν _ _).mpr
    change HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π.representation J.ν
      (fun y => H ((chart w).symm (chart w y))) _
    simp only [Homeomorph.symm_apply_apply]
    exact J.integral v (w.rep⁻¹ * g)

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
/-- The factors here multiply the translation and the integral respectively. -/
theorem normalized (R : SameLeviFamily D.M π.representation) (κ c : ℂ)
    (hr : R D.toLevi w.pullback = c • J.sameLevi) (f : D.sections π.representation) :
    w.normalizedOperator π.representation R κ f = (κ * c) • J.weyl f := by
  unfold Lift.normalizedOperator Lift.Transports.normalized Lift.Transports.left
  rw [hr]
  let L := (w.transports_pullback.conjugator.left π.representation).toIntertwiningMap
  change κ • L (c • J.sameLevi f) = (κ * c) • L (J.sameLevi f)
  rw [map_smul, mul_smul]

end StandardIntegral
end

namespace SortedModel.Refined
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  [SecondCountableTopology X.G] {A : SortedModel X} {Q : Parabolic X.G}
  (C : A.Refined Q) {K : OpenSubgroup X.G} (W : WeylDiagram.{g,max g r} K)
  (a : (W.P₂.induced 0).act.Equiv (C.F.ind C.π.representation))
  (b : X.I.act.Equiv (W.I.induced 0).act)

/-- The standard integral in the common Levi suffices for the selected summand
when the given arrow is the normalized Weyl operator in these coordinates. -/
theorem standard_reordering (D : A.Decomposition) (paired : X.I.act.IntertwiningMap X.I.act)
    {B : Subgroup X.G} {E : Parabolic X.G} {w : Lift C.F E}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    (J : StandardIntegral w C.π)
    (e₁ : (W.left.P₁.induced 0).act.Equiv (E.ind (w.act C.π.representation)))
    (closed : IsClosed (C.F.M : Set X.G)) (flags : ReorderingFlags.{u,g} w Q.P B)
    (R : SameLeviFamily C.F.M C.π.representation) {κ c : ℂ} (hκ : κ ≠ 0) (hc : c ≠ 0)
    (hr : R C.F.toLevi w.pullback = c • J.sameLevi)
    (arrow : ∀ f, e₁ (W.left.reorder 0 f) = w.normalizedOperator C.π.representation R κ (a f)) :
    (D.maps (C.column W a b) paired).Reordering (C.column W a b) Q B := by
  let := J.measure_finite
  let := J.measure_positive
  exact C.compact_reordering W a b D paired J.measure J.weyl e₁ closed flags J.realizes
    (mul_ne_zero hκ hc) (fun f => (arrow f).trans (J.normalized R κ c hr (a f)))

end SortedModel.Refined
end Langlands.Endoscopy.CoTempered.MainDiagram
