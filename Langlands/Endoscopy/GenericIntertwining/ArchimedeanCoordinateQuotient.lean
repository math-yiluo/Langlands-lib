import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCoordinateHaar

/-! # Coordinate-normalized measures on Weyl quotients -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive MeasureTheory MeasureTheory.Measure Module
open scoped NNReal ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

namespace WeylLift

variable (w : WeylLift P Q) [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- The quotient Borel structure is final for the projection from the radical. -/
theorem measurableSet_domain_iff [MeasurableSpace (radical Q)] [BorelSpace (radical Q)]
    {s : Set w.domain} :
    MeasurableSet s ↔ MeasurableSet ((Quotient.mk _ : radical Q → w.domain) ⁻¹' s) := by
  let f := w.complementHomeomorph w.hasOppositeRepresentatives
  let p : radical Q → w.domain := Quotient.mk _
  let g : w.domain → radical Q := Subtype.val ∘ f.symm
  have hp : Measurable p :=
    (QuotientIntegration.leftQuotient_isOpenQuotientMap w.intersection).continuous.measurable
  have hg : Measurable g := (continuous_subtype_val.comp f.symm.continuous).measurable
  have hpg : p ∘ g = id := by
    funext x
    exact f.apply_symm_apply x
  refine ⟨fun h => hp h, fun h => ?_⟩
  change MeasurableSet (p ⁻¹' s) at h
  have hs := hg h
  rwa [← Set.preimage_comp, hpg, Set.preimage_id] at hs

/-- Haar measure in the given inversion coordinates, projected from the complement. -/
def coordinateQuotient (A : Basis ι ℝ w.reverseSpace) (r : ℝ≥0) : Measure w.domain :=
  (CoordinateHaar.measure A r).map w.expDomain

variable (A : Basis ι ℝ w.reverseSpace) (r : ℝ≥0)

/-- The complementary subgroup gets the exponential pushforward with the same normalization. -/
theorem coordinateQuotient_eq_complement [MeasurableSpace w.complement] [BorelSpace w.complement]
    (hr : r ≠ 0) :
    IsHaarMeasure ((CoordinateHaar.measure A r).map w.reverseExpHomeomorph) ∧
    w.coordinateQuotient A r = w.quotientHaar w.hasOppositeRepresentatives
      ((CoordinateHaar.measure A r).map w.reverseExpHomeomorph) := by
  have := CoordinateHaar.isAddHaarMeasure A hr
  exact ⟨w.haar_reverseExpHomeomorph _, w.map_expDomain _⟩

theorem coordinateQuotient_laws (hr : r ≠ 0) :
    w.MeasureLaw (w.coordinateQuotient A r) ∧ (w.coordinateQuotient A r ≠ 0) ∧
      SigmaFinite (w.coordinateQuotient A r) ∧ IsFiniteMeasureOnCompacts (w.coordinateQuotient A r) := by
  have := CoordinateHaar.isAddHaarMeasure A hr
  exact ⟨w.measureLaw_expDomain _, w.map_expDomain_ne_zero _, w.sigmaFinite_map_expDomain _,
    w.finite_map_expDomain _⟩

/-- Pushforward directly from ordinary real coordinates. -/
theorem coordinateQuotient_eq_map : w.coordinateQuotient A r =
    (r ^ finrank ℝ w.reverseSpace • (volume : Measure (ι → ℝ))).map
      (w.expDomain ∘ A.equivFun.symm) := by
  have hm : Measurable A.equivFun.symm := A.equivFunL.symm.continuous.measurable
  rw [coordinateQuotient, CoordinateHaar.eq_map, Measure.map_map w.expDomain.measurable hm]

theorem coordinateQuotient_probability (he : w.inversions = ∅) :
    IsProbabilityMeasure (w.coordinateQuotient A r) := by
  have : Subsingleton w.reverseSpace := by
    constructor
    intro X Y
    apply w.expDomain.injective
    exact (w.class_eq_one w.hasOppositeRepresentatives he _).trans
      (w.class_eq_one w.hasOppositeRepresentatives he _).symm
  have hu : parallelepiped A = Set.univ := by
    have hn : (parallelepiped A).Nonempty := by
      by_contra! hempty
      have hz := A.addHaar_self
      rw [hempty, measure_empty] at hz
      exact zero_ne_one hz
    exact Set.eq_univ_of_forall fun x => (Subsingleton.elim hn.choose x) ▸ hn.choose_spec
  constructor
  rw [coordinateQuotient, Measure.map_apply w.expDomain.measurable MeasurableSet.univ,
    Set.preimage_univ, CoordinateHaar.measure, Module.finrank_zero_of_subsingleton,
    pow_zero, one_smul, ← hu, A.addHaar_self]

/-- Comparison under any change of quotient chart that is linear in exponential coordinates. -/
theorem map_coordinateQuotient {P' Q' : ParabolicPair R} (w' : WeylLift P' Q')
    [MeasurableSpace w'.domain] [BorelSpace w'.domain] (D : Basis κ ℝ w'.reverseSpace)
    (l : w.reverseSpace ≃L[ℝ] w'.reverseSpace) (j : ι ≃ κ) (f : w.domain → w'.domain)
    (hf : f ∘ w.expDomain = w'.expDomain ∘ l) :
    (w.coordinateQuotient A r).map f = CoordinateHaar.factor A D l j • w'.coordinateQuotient D r := by
  have he : f = w'.expDomain ∘ l ∘ w.expDomain.symm := by
    funext x
    obtain ⟨y, rfl⟩ := w.expDomain.surjective x
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using congrFun hf y
  have hm : Measurable f := he ▸ (w'.expDomain.measurable.comp (l.continuous.measurable.comp
    w.expDomain.symm.measurable))
  rw [coordinateQuotient, Measure.map_map hm w.expDomain.measurable, hf,
    ← Measure.map_map w'.expDomain.measurable l.continuous.measurable,
    CoordinateHaar.map_measure A D l j, Measure.map_smul _ w'.expDomain.measurable.aemeasurable,
    coordinateQuotient]

end WeylLift

namespace RootBases

/-- The common-source normalization is the coordinate normalization in its transported basis. -/
theorem quotient_eq_coordinateQuotient (B : RootBases S) (r : ℝ≥0)
    (a : WeylLift S P) (b : WeylLift S Q)
    [MeasurableSpace (a.ratio b).domain] [BorelSpace (a.ratio b).domain] :
    B.quotient r a b = (a.ratio b).coordinateQuotient (B.inversionBasis b (a.ratio b)) r := rfl

end RootBases

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {c : WeylLift P S}
  [MeasurableSpace a.domain] [BorelSpace a.domain] [MeasurableSpace b.domain] [BorelSpace b.domain]
  [MeasurableSpace c.domain] [BorelSpace c.domain]
  (A : Basis ι ℝ a.reverseSpace) (D : Basis κ ℝ b.reverseSpace) (C : Basis τ ℝ c.reverseSpace)
  (r : ℝ≥0) (p : Product a b c) (h : a.NoCancellation b) (j : (ι ⊕ κ) ≃ τ)

/-- For a length-additive product, the only change of normalization is the inverse absolute
Jacobian of the linear sum map; no unit or exact equality of lifts is required of `p.z`. -/
theorem map_coordinateQuotient (hr : r ≠ 0) :
    ((a.coordinateQuotient A r).prod (b.coordinateQuotient D r)).map (p.oppositeProduct h).chart =
      CoordinateHaar.factor (A.prod D) C (p.inversionSum h) j • c.coordinateQuotient C r := by
  have := CoordinateHaar.isAddHaarMeasure A hr
  have := CoordinateHaar.isAddHaarMeasure D hr
  rw [WeylLift.coordinateQuotient, WeylLift.coordinateQuotient, p.map_chart_expDomain h,
    ← Measure.map_map c.expDomain.measurable (p.inversionSum h).continuous.measurable,
    CoordinateHaar.prod, CoordinateHaar.map_measure (A.prod D) C (p.inversionSum h) j,
    Measure.map_smul _ c.expDomain.measurable.aemeasurable, WeylLift.coordinateQuotient]

/-- Product preservation follows from a signed permutation of the chosen real coordinates. -/
theorem measurePreserving_coordinateQuotient (hr : r ≠ 0) (s : τ → ℝˣ)
    (hs : ∀ k, |(s k : ℝ)| = 1)
    (hcoord : ∀ k, p.inversionSum h (A.prod D (j.symm k)) = (s k : ℝ) • C k) :
    MeasurePreserving (p.oppositeProduct h).chart
      ((a.coordinateQuotient A r).prod (b.coordinateQuotient D r)) (c.coordinateQuotient C r) := by
  have := a.countableBase_domain
  have := b.countableBase_domain
  refine ⟨(h.productHomeomorph
    a.hasOppositeRepresentatives b.hasOppositeRepresentatives p.z p.rep).measurable, ?_⟩
  rw [p.map_coordinateQuotient A D C r h j hr,
    CoordinateHaar.factor_of_units _ _ _ _ s hcoord]
  simp [hs]

end Product

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
