import Langlands.Endoscopy.GenericIntertwining.ComplementIntegral
import Langlands.Endoscopy.GenericIntertwining.JacquetStages

/-! # Transport of the quotient measure to a full inner radical -/

noncomputable section
open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.Refinement

open Aubert.General HarmonicAnalysis.SmoothWeakIntegral QuotientIntegration

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G} {D : OuterParabolic Q L U}
  {S T : Refinement D} {Y : Subgroup T.N} {w : L}

/-- A subgroup of the ambient target radical which is a full set of quotient
representatives and identifies pointwise with the inner target radical. -/
structure FullRadical (S T : Refinement D) (w : L) (Y : Subgroup T.N) where
  complement : ClosedComplement ((movedRadical S.N (w : G)).subgroupOf T.N) Y
  inner : Y ≃ₜ* T.N.subgroupOf L
  point : ∀ y : Y, (inner y).val.val = y.val.val

namespace FullRadical

variable (c : FullRadical S T w Y) [SecondCountableTopology G]

local notation "A" => WeylQuotient S.N T.N (w : G)
local notation "B" => WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w
local notation "I" => T.N.subgroupOf L

/-- The inner quotient map is a homeomorphism in the full radical case. -/
def chart : I ≃ₜ B :=
  let : LocallyCompactSpace T.N := T.closed.locallyCompactSpace
  let : SecondCountableTopology T.N := TopologicalSpace.Subtype.secondCountableTopology (T.N : Set G)
  (c.inner.symm.toHomeomorph.trans c.complement.quotient).trans (S.weylQuotientEquiv T w)

@[simp] theorem chart_apply (y : I) : c.chart y = Quotient.mk _ y := by
  apply (S.weylQuotientEquiv T w).symm.injective
  rw [weylQuotientEquiv_symm_mk]
  have h := (S.weylQuotientEquiv T w).symm_apply_apply (Quotient.mk _ (c.inner.symm y).val)
  refine h.trans (congrArg (Quotient.mk _) (Subtype.ext ?_))
  have he := c.point (c.inner.symm y)
  rw [c.inner.apply_symm_apply] at he
  exact he.symm

variable [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace (T.N.subgroupOf L)] [BorelSpace (T.N.subgroupOf L)]

/-- Push the chosen measure to the literal inner radical. -/
def innerMeasure (η : Measure Y) : Measure I := η.map c.inner

omit [SecondCountableTopology G] in
theorem haar (η : Measure Y) [η.IsHaarMeasure] : (c.innerMeasure η).IsHaarMeasure :=
  c.inner.isHaarMeasure_map η

variable [MeasurableSpace (WeylQuotient S.N T.N (w : G))]
  [BorelSpace (WeylQuotient S.N T.N (w : G))]
  [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]
  [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) w)]

/-- The two maps to the inner quotient transport exactly the same measure. -/
theorem map_quotient (η : Measure Y) :
    (η.map (fun y : Y => (Quotient.mk _ y.val : A))).map (S.weylQuotientEquiv T w) =
      (c.innerMeasure η).map c.chart := by
  let : LocallyCompactSpace T.N := T.closed.locallyCompactSpace
  let : SecondCountableTopology T.N := TopologicalSpace.Subtype.secondCountableTopology (T.N : Set G)
  change (η.map c.complement.quotient).map (S.weylQuotientEquiv T w) =
    (η.map c.inner.toHomeomorph).map c.chart
  rw [Measure.map_map (S.weylQuotientEquiv T w).continuous.measurable
      c.complement.quotient.continuous.measurable,
    Measure.map_map c.chart.continuous.measurable c.inner.continuous.measurable]
  congr 1
  funext y
  change _ = S.weylQuotientEquiv T w (c.complement.quotient (c.inner.symm (c.inner y)))
  rw [c.inner.symm_apply_apply]
  rfl

/-- The inner weak integral on the transported ambient quotient is exactly the
integral over the full inner radical. No scalar change of Haar measure occurs. -/
theorem integral_iff {M : Type*} [Group M] [TopologicalSpace M]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ M V)
    (η : Measure Y) (f : L → V) (x : L) (a : V) :
    HasWeylIntegral ρ (S.N.subgroupOf L) I w
      ((η.map (fun y : Y => (Quotient.mk _ y.val : A))).map (S.weylQuotientEquiv T w)) f x a ↔
      HasIntegral ρ (c.innerMeasure η) (fun y : I => f (w⁻¹ * y.val * x)) a := by
  rw [c.map_quotient η]
  let F : B → V := fun q => f (w⁻¹ * (c.chart.symm q).val * x)
  have hf (y : I) : F (Quotient.mk _ y) = f (w⁻¹ * y.val * x) := by
    change f (w⁻¹ * (c.chart.symm (Quotient.mk _ y)).val * x) = _
    rw [← c.chart_apply y, c.chart.symm_apply_apply]
  refine (hasWeylIntegral_iff_of_formula F hf).trans ?_
  have he : F ∘ c.chart = fun y : I => f (w⁻¹ * y.val * x) := by
    funext y
    exact congrArg (fun z : I => f (w⁻¹ * z.val * x)) (c.chart.symm_apply_apply y)
  rw [← he]
  exact hasIntegral_map_equiv_iff (ρ := ρ) c.chart.toMeasurableEquiv (c.innerMeasure η) F a

end FullRadical
end Langlands.Endoscopy.GenericIntertwining.Refinement
