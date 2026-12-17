import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Right invariance and normalization of the Weyl product measure -/

noncomputable section
open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining

open QuotientIntegration

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}

/-- The subgroup giving the left quotient for the integral. -/
abbrev Lift.kernel (a : Lift D E) := (movedRadical D.N a.rep).subgroupOf E.N

namespace LiftProduct

variable (p : LiftProduct a b w)

include p in
/-- Conjugation by the second representative carries the moved first
radical to the moved composite radical, since the discrepancy normalizes
the source radical. -/
theorem mem_moved (g : G) : g ∈ movedRadical D.N a.rep ↔
    b.rep * g * b.rep⁻¹ ∈ movedRadical D.N w.rep := by
  change a.rep⁻¹ * g * (a.rep⁻¹)⁻¹ ∈ D.N ↔
    w.rep⁻¹ * (b.rep * g * b.rep⁻¹) * (w.rep⁻¹)⁻¹ ∈ D.N
  rw [inv_inv, inv_inv, p.rep]
  have he : (b.rep * a.rep * (p.z : G))⁻¹ * (b.rep * g * b.rep⁻¹) *
      (b.rep * a.rep * (p.z : G)) =
      (p.z : G)⁻¹ * (a.rep⁻¹ * g * a.rep) * ((p.z : G)⁻¹)⁻¹ := by group
  rw [he]
  exact Subgroup.mem_normalizer_iff.mp
    (D.split.levi_le_normalizer (D.M.inv_mem p.z.property)) _

end LiftProduct

namespace WeylProductCoordinates

variable [IsTopologicalGroup G] (c : WeylProductCoordinates a b)
  (p : LiftProduct a b w)

/-- Changing the representative of the second variable after translation
leaves an element in the transported middle radical. -/
theorem remainder_mem (g : F.N) (y : b.domain) :
    (c.v y : G) * g * (c.v (rightTranslate b.kernel g y) : G)⁻¹ ∈ movedRadical E.N b.rep := by
  have he : (Quotient.mk _ (c.v (rightTranslate b.kernel g y)) : b.domain) =
      Quotient.mk _ (c.v y * g) := by
    rw [c.section_v, ← rightTranslate_mk b.kernel, c.section_v]
  have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  exact hh

def remainder (g : F.N) (y : b.domain) : E.N :=
  ⟨b.rep⁻¹ * ((c.v y : G) * g * (c.v (rightTranslate b.kernel g y) : G)⁻¹) * b.rep, by
    have h := c.remainder_mem g y
    change b.rep⁻¹ * _ * (b.rep⁻¹)⁻¹ ∈ E.N at h
    rwa [inv_inv] at h⟩

include p in
/-- On the chart right translation acts by right translations on the base
and the fibers. The fiber translation may depend on the base point. -/
theorem chart_translate (g : F.N) (x : a.domain) (y : b.domain) :
    rightTranslate w.kernel g (c.chart w (x,y)) =
      c.chart w (rightTranslate a.kernel (c.remainder g y) x, rightTranslate b.kernel g y) := by
  let x' := rightTranslate a.kernel (c.remainder g y) x
  let y' := rightTranslate b.kernel g y
  have he : (Quotient.mk _ (c.u x * c.remainder g y) : a.domain) =
      Quotient.mk _ (c.u x') := by
    rw [c.section_u, ← rightTranslate_mk a.kernel, c.section_u]
  have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have hr : (c.u x' : G) * ((c.u x : G) * c.remainder g y)⁻¹ ∈ movedRadical D.N a.rep := hh
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change (b.rep * (c.u x' : G) * b.rep⁻¹ * c.v y') *
    (b.rep * (c.u x : G) * b.rep⁻¹ * c.v y * g)⁻¹ ∈ movedRadical D.N w.rep
  convert (p.mem_moved _).mp hr using 1
  change _ = b.rep * ((c.u x' : G) * ((c.u x : G) *
    (b.rep⁻¹ * ((c.v y : G) * g * (c.v y' : G)⁻¹) * b.rep))⁻¹) * b.rep⁻¹
  group

variable [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  [BorelSpace w.domain] (μ : Measure a.domain) (ν : Measure b.domain)
  [SFinite μ] [SFinite ν]

include p in
/-- The product pushes forward to a right-invariant measure. Only
measurability of the combined chart is needed for this calculation. -/
theorem map_right_invariant (hc : Measurable (c.chart w))
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : F.N, MeasurePreserving (rightTranslate b.kernel g) ν ν) (g : F.N) :
    MeasurePreserving (rightTranslate w.kernel g) ((μ.prod ν).map (c.chart w))
      ((μ.prod ν).map (c.chart w)) := by
  have hg := (rightTranslate w.kernel g).continuous.measurable
  refine ⟨hg, ?_⟩
  ext S hS
  rw [Measure.map_apply hg hS, Measure.map_apply hc (hg hS), Measure.map_apply hc hS,
    Measure.prod_apply_symm (hc (hg hS)), Measure.prod_apply_symm (hc hS),
    ← (hν g).lintegral_comp (measurable_measure_prodMk_right (hc hS))]
  apply lintegral_congr
  intro y
  let y' := rightTranslate b.kernel g y
  have hs : MeasurableSet ((fun x => (x, y')) ⁻¹' (c.chart w ⁻¹' S)) :=
    (measurable_id.prodMk measurable_const) (hc hS)
  have he := Measure.map_apply (μ := μ) (hμ (c.remainder g y)).measurable hs
  rw [(hμ _).map_eq] at he
  refine Eq.trans ?_ he.symm
  apply congrArg μ
  ext x
  exact Iff.of_eq (congrArg (· ∈ S) (c.chart_translate p g x y))

variable [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace F.N] [BorelSpace F.N]
  [MeasurableSpace w.kernel] [BorelSpace w.kernel]
  (κ : Measure w.kernel) [κ.IsHaarMeasure] [κ.Regular] [κ.IsMulRightInvariant]
  (ξ : Measure w.domain) [ξ.Regular]

include p κ in
/-- For regular measures one volume comparison suffices, provided the
intersection subgroup has a regular bi-invariant Haar measure. -/
theorem measurePreserving_of_mass (hc : Measurable (c.chart w))
    [((μ.prod ν).map (c.chart w)).Regular]
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : F.N, MeasurePreserving (rightTranslate b.kernel g) ν ν)
    (hξ : ∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) ξ ξ)
    (S : Set w.domain) (hS : MeasurableSet S) (h₀ : ξ S ≠ 0) (hfin : ξ S ≠ ⊤)
    (hvol : (μ.prod ν) (c.chart w ⁻¹' S) = ξ S) :
    MeasurePreserving (c.chart w) (μ.prod ν) ξ := by
  let η := (μ.prod ν).map (c.chart w)
  let : LocallyCompactSpace F.N := F.closed.locallyCompactSpace
  have hclosed : IsClosed (w.kernel : Set F.N) :=
    D.closed.preimage
      (show Continuous (fun g : F.N => w.rep⁻¹ * (g : G) * (w.rep⁻¹)⁻¹) by fun_prop)
  have hm : η S = ξ S := (Measure.map_apply hc hS).trans hvol
  have hξ₀ : ξ ≠ 0 := fun h => h₀ (by rw [h]; rfl)
  have hη₀ : η ≠ 0 := fun h => h₀ (by rw [← hm, h]; rfl)
  obtain ⟨r, _, he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient w.kernel hclosed κ
    η ξ hη₀ hξ₀ (c.map_right_invariant p μ ν hc hμ hν) hξ
  have hs : ENNReal.ofReal r = 1 := by
    apply (ENNReal.mul_left_inj h₀ hfin).mp
    rw [one_mul]
    exact (congrArg (fun m : Measure w.domain => m S) he).symm.trans hm
  exact ⟨hc, he.trans (by rw [hs, one_smul])⟩

end WeylProductCoordinates
end Langlands.Endoscopy.GenericIntertwining
