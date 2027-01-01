import Langlands.Stabilization.Geometric.LocalTransferCentre
import Langlands.Stabilization.Geometric.LocalNormGerms

/-! # Extending the height projection from rational matches -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.TransferCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted Local.HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {L : SourceLevi X M} {G : SourceCentre X} {C : SourceCentre M}
  {e : LocalWeightedDatum M (WeilAt k)} {A : Type} [AddCommGroup A]
  (B : TransferCentre e C) (H : AuxiliaryHeight e.Y A)

abbrev sourcePoint (x : e.pair.N.Pairs e.Y.E) : Regular M.α :=
  ⟨x.val.2, x.property.2.1⟩

abbrev rowHeight (x : e.pair.N.Pairs e.Y.E) := H.chart.height x.val.1.val

/-- Only pairs with rational matches enter this condition. -/
def SameHeight (H : AuxiliaryHeight e.Y A) : Prop :=
  ∀ x y : e.pair.N.Pairs e.Y.E, rowHeight H x = rowHeight H y →
    (twistedHeight M.α).height x.val.2 = (twistedHeight M.α).height y.val.2

private abbrev step (z : B.lifts) := H.chart.linear (Additive.ofMul z.val)

private theorem shift_pair (z : B.lifts) (x : e.pair.N.Pairs e.Y.E) :
    rowHeight H ((B.compatible z).pair x) = rowHeight H x + B.step H z :=
  height_mul_left H.chart z.val x.val.1.val

private def orbit (b : A) := range fun z : B.lifts => b + B.step H z

private theorem orbit_shift (z : B.lifts) (b : A) :
    B.orbit H (b + B.step H z) = B.orbit H b := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨z * w, by simp only [step, Subgroup.coe_mul, ofMul_mul, map_add, add_assoc]⟩
  · rintro ⟨w, rfl⟩
    refine ⟨z⁻¹ * w, ?_⟩
    simp only [step, Subgroup.coe_mul, Subgroup.coe_inv, ofMul_mul, ofMul_inv,
      map_add, map_neg, add_assoc, add_neg_cancel_left]

private def anchor (b : A) : A := (show (B.orbit H b).Nonempty from range_nonempty _).choose

private theorem anchor_shift (z : B.lifts) (b : A) :
    B.anchor H (b + B.step H z) = B.anchor H b := by
  unfold anchor
  congr 1
  exact B.orbit_shift H z b

private theorem exists_step (b : A) : ∃ z : B.lifts, B.anchor H b + B.step H z = b := by
  have ha : B.anchor H b ∈ B.orbit H b := (show (B.orbit H b).Nonempty from
    range_nonempty _).choose_spec
  obtain ⟨w, hw⟩ := ha
  refine ⟨w⁻¹, ?_⟩
  change b + B.step H w = _ at hw
  rw [← hw]
  simp only [step, Subgroup.coe_inv, ofMul_inv, map_neg, add_neg_cancel_right]

private def back (b : A) : B.lifts := (B.exists_step H b).choose

private theorem step_back (b : A) : B.step H (B.back H b) = b - B.anchor H b :=
  eq_sub_of_add_eq ((add_comm _ _).trans (B.exists_step H b).choose_spec)

private def pick (b : A) : e.pair.N.Pairs e.Y.E :=
  if h : ∃ x : e.pair.N.Pairs e.Y.E, rowHeight H x = b then h.choose else B.base

/-- A match over a chosen representative height is translated back. For an
orbit without any matches the same rule translates a fixed base pair. -/
def representative (b : A) : e.pair.N.Pairs e.Y.E :=
  (B.compatible (B.back H b)).pair (B.pick H (B.anchor H b))

theorem rowHeight_representative (x : e.pair.N.Pairs e.Y.E) :
    rowHeight H (B.representative H (rowHeight H x)) = rowHeight H x := by
  let b := rowHeight H x
  have h : ∃ y : e.pair.N.Pairs e.Y.E, rowHeight H y = B.anchor H b := by
    refine ⟨(B.compatible (B.back H b)⁻¹).pair x, ?_⟩
    rw [B.shift_pair]
    change b + B.step H (B.back H b)⁻¹ = _
    rw [show B.step H (B.back H b)⁻¹ = -B.step H (B.back H b) by
      simp only [step, Subgroup.coe_inv, ofMul_inv, map_neg], B.step_back]
    abel
  change rowHeight H (B.representative H b) = b
  rw [representative, B.shift_pair, pick, dite_eq_left h, h.choose_spec, B.step_back]
  abel

private theorem representative_translate (z : B.lifts) (b : A) :
    rowHeight H (B.representative H (b + B.step H z)) =
      rowHeight H ((B.compatible z).pair (B.representative H b)) := by
  simp only [representative, shift_pair, step_back, anchor_shift]
  abel

/-- An extension to all heights taking values realized by regular source points. -/
def project (b : A) := (twistedHeight M.α).height (B.representative H b).val.2

variable {H} (same : SameHeight (e := e) H)
include same in
theorem project_pair (x : e.pair.N.Pairs e.Y.E) :
    B.project H (rowHeight H x) = (twistedHeight M.α).height x.val.2 :=
  same _ _ (B.rowHeight_representative H x)

include same in
theorem project_translate (inc : SourceCentre.Inclusion G C L) (z : B.lifts) (b : A) :
    leviHeight L.L (B.project H (b + H.chart.linear (Additive.ofMul z.val))) =
      leviHeight L.L (B.project H b) +
        (twistedHeight X.α).linear (Additive.ofMul (inc.lift (B.π z)).val) := by
  have he := same _ _ (B.representative_translate H z b)
  let p := sourcePoint (B.representative H b)
  change B.project H (b + B.step H z) = (twistedHeight M.α).height (C.shift (B.π z) p).val at he
  rw [he, leviHeight_point, inc.point, height_mul_left]
  exact congrArg (· + _) (leviHeight_point L.L p.val).symm

variable (D : SourceHeight M) (n : TransferParameters e D.param H.fibres)

private def adjust (c : H.fibres.T) : D.param.T :=
  if B.project H (H.height c) = D.height (n.norm c) then n.norm c
  else D.param.P.value (B.representative H (H.height c)).val.2

private theorem continuous_adjust : Continuous (B.adjust D n) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  have hn := (D.loc.comp_continuous n.continuous).eventually_eq c
  by_cases h : B.project H (H.height c) = D.height (n.norm c)
  · apply n.continuous.continuousAt.congr
    filter_upwards [H.loc.eventually_eq c, hn] with a ha he
    change D.height (n.norm a) = D.height (n.norm c) at he
    rw [adjust, ite_eq_left (by rw [ha, he]; exact h)]
  · apply (continuousAt_const (y := D.param.P.value
      (B.representative H (H.height c)).val.2)).congr
    filter_upwards [H.loc.eventually_eq c, hn] with a ha he
    change D.height (n.norm a) = D.height (n.norm c) at he
    rw [adjust, ha, he, ite_eq_right h]

include same in
theorem height_on_match (r : e.pair.N.rows e.Y.E) (p : Regular M.α)
    (hp : p.val ∈ e.pair.N.locus e.Y.E r.val) :
    B.project H (H.height (H.parameter.index r.val)) =
      D.height (n.norm (H.parameter.index r.val)) := by
  change B.project H (H.height (H.fibres.Q.value (e.Y.E.project r.val.val))) =
    D.height (n.norm (H.fibres.Q.value (e.Y.E.project r.val.val)))
  rw [← H.factors, ← n.matching r p hp]
  exact (B.project_pair same ⟨(r.val, p.val), hp⟩).trans (D.factors p)

/-- Retain the original parameter wherever the height already agrees.
On the clopen complement use an occupied parameter of the desired height. -/
def transferParameters (D : SourceHeight M) (n : TransferParameters e D.param H.fibres)
    (same : SameHeight (e := e) H) :
    TransferParameters e D.param H.fibres where
  norm := B.adjust D n
  continuous := B.continuous_adjust D n
  matching r p hp := by
    rw [adjust, ite_eq_left (by exact B.height_on_match same D n r p hp)]
    exact n.matching r p hp

theorem norm_on_closure {c : H.fibres.T}
    (hc : c ∈ closure (range fun x : e.pair.N.Pairs e.Y.E =>
      H.parameter.index x.val.1)) :
    (B.transferParameters D n same).norm c = n.norm c := by
  refine closure_minimal ?_ (isClosed_eq (B.transferParameters D n same).continuous
    n.continuous) hc
  rintro _ ⟨x, rfl⟩
  let r : e.pair.N.rows e.Y.E := ⟨x.val.1, x.property.1⟩
  exact ((B.transferParameters D n same).matching r (sourcePoint x) x.property).symm.trans
    (n.matching r (sourcePoint x) x.property)

theorem norm_height (c : H.fibres.T) :
    B.project H (H.height c) = D.height ((B.transferParameters D n same).norm c) := by
  change _ = D.height (B.adjust D n c)
  unfold adjust
  split
  · assumption
  · exact D.factors (sourcePoint (B.representative H (H.height c)))

theorem occupiedLimits (lim : n.OccupiedLimits L) :
    (B.transferParameters D n same).OccupiedLimits L := by
  intro c
  change B.adjust D n c ∈ _ → (D.param.fibre (B.adjust D n c)).Nonempty
  unfold adjust
  split
  · exact lim c
  · exact fun _ => D.occupied _

/-- Height and central translation data for the supplementary formula,
using only equality of source heights over matched heights. -/
def projection (D : SourceHeight M) (n : TransferParameters e D.param H.fibres)
    (inc : SourceCentre.Inclusion G C L) (same : SameHeight (e := e) H) :
    AuxiliaryProjection L G e H B.full where
  source := D
  transfer := B.transferParameters D n same
  project := B.project H
  norm_height := B.norm_height same D n
  lift z := inc.lift (B.π z)
  translate := B.project_translate same inc

end Langlands.Stabilization.Geometric.TransferCentre
