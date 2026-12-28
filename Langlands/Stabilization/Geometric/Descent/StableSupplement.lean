import Langlands.Stabilization.Geometric.Descent.StableInversion
import Langlands.Stabilization.Geometric.Descent.StableJordanIndex
import Langlands.Stabilization.Geometric.Descent.TamagawaIso
import Langlands.Stabilization.Geometric.Descent.EllipticTransport

/-! # Identifying the supplementary row in the ordinary comparison -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.TrivialQuotient.PlainStableRows

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {G : GlobalKGroup F}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {N : CoefficientFamilies.{0,0,0,0} D} {P : PlainStableRows W N}
    {p : (globalCharacter G).Part S} {j : D.delta p}
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)

/-- A stable elliptic label with an elliptic bounded global lift. The
 descendant coefficient at the label is allowed to vanish. -/
structure LiftedIndex (P : PlainStableRows W N) {p : (globalCharacter G).Part S} (j : D.delta p) where
  stable : (⟨p, j⟩ : D.ΔE) ∈ N.Δell ∧ D.admissibleΔE ⟨p, j⟩
  lift : P.Lifts ⟨⟨p, j⟩, stable⟩

theorem lifted_of_prediction (hn : P.prediction ⟨p, j⟩ ≠ 0) : Nonempty (P.LiftedIndex j) := by
  have hj := P.prediction_support hn
  by_contra he
  apply hn
  rw [P.prediction_eq ⟨⟨p, j⟩, hj⟩]
  exact finsum_eq_zero_of_forall_eq_zero fun d =>
    dite_eq_right fun hd => he ⟨⟨hj, ⟨d, hd⟩⟩⟩

theorem no_lift (P : PlainStableRows W N) (h : ∀ j : D.delta p, IsEmpty (P.LiftedIndex j)) :
    (Function.support fun j : D.delta p => P.prediction ⟨p, j⟩).Finite ∧
      ∀ i : D.gamma p, P.supplement ⟨p, i⟩ = 0 := by
  have hz (j : D.delta p) : P.prediction ⟨p, j⟩ = 0 :=
    by_contra fun hn => (h j).false (lifted_of_prediction hn).some
  exact ⟨Set.finite_empty.subset fun j hj => (hj (hz j)).elim,
    fun i => finsum_eq_zero_of_forall_eq_zero fun j => mul_eq_zero_of_left (hz j) _⟩

namespace LiftedIndex

variable (X : P.LiftedIndex j)

abbrev a : {b // b ∈ N.Δell ∧ D.admissibleΔE b} := ⟨⟨p, j⟩, X.stable⟩

abbrev term := P.term X.a X.lift

/-- The Tamagawa quotient after removing the nonzero indicator. -/
def ratio : ℂ := (tamagawaFactor (P.data X.a).choice : ℂ) * (tamagawaFactor X.term.choice : ℂ)⁻¹

abbrev coeff (b : ↥X.term.slice.D.Δunip) :=
  X.term.slice.C.bEll ⟨X.term.l, X.term.slice.descendant⟩ b.val

include hsc in
theorem prediction_eq : P.prediction ⟨p, j⟩ = X.ratio * X.coeff X.term.a := by
  have hs := P.subsingleton hsc X.a
  have hc := (X.term.slice.coordinate_iff hsc X.term.a).mp X.term.decomposition
  have hi : ((P.data X.a).rep X.lift.val).indicator = 1 :=
    ite_eq_left ((stableIndicator_ne_zero_iff _ _ _).mp X.lift.property)
  rw [P.prediction_eq X.a, finsum_eq_single _ X.lift.val (fun d hd => (hd (hs.elim d _)).elim),
    StableSum.singleSummand, dite_eq_left X.lift.property]
  change ((P.data X.a).rep X.lift.val).indicator * (tamagawaFactor (P.data X.a).choice : ℂ) *
    (tamagawaFactor X.term.choice : ℂ)⁻¹ * X.coeff X.term.slice.coordinate = _
  rw [hi, one_mul, ← hc]
  rfl

variable {k : D.delta p} (Y : P.LiftedIndex k)

/-- Compare the two descendant models at the same ambient part. The
 compatibility on tests is imposed before taking Jordan coordinates. -/
structure Comparison where
  component : (P.base Y.a).i = (P.base X.a).i
  models : (Y.term.H.component Y.term.l).G ≅ (X.term.H.component X.term.l).G
  transport : EllipticTransport M Y.term.slice.D X.term.slice.D
  left : Y.term.slice.C = transport.left W.b
  right : X.term.slice.C = transport.right W.b
  invariant : ∀ v ∈ Y.term.slice.U.adm, (transport.left W.b).invariantForm elliptic v =
    (transport.right W.b).invariantForm elliptic (transport.basis.test v)
  unipotent : transport.basis.endoscopic Y.term.a.val ∈ X.term.slice.D.Δunip
  germs : ∀ f, ∃ v, Y.term.slice.J.ambientGerm D .stable f =
    Y.term.slice.J.descendantGerm Y.term.slice.D .stable v ∧
    X.term.slice.J.ambientGerm D .stable f =
      X.term.slice.J.descendantGerm X.term.slice.D .stable (transport.basis.test v)

namespace Comparison

variable {X Y} (L : X.Comparison Y)

abbrev image : ↥X.term.slice.D.Δunip := ⟨_, L.unipotent⟩

include L in
theorem ratio_eq : Y.ratio = X.ratio := by
  have ha := tamagawaFactor_iso (G.component (P.base Y.a).i).reductive
    (G.component (P.base X.a).i).reductive (P.data Y.a).choice (P.data X.a).choice
    (eqToIso (congrArg (fun i => (G.component i).G) L.component))
  have ht := tamagawaFactor_iso
    (IsConnectedReductive.of_iso Y.term.E.iso.symm (Y.term.H.component Y.term.l).reductive)
    (IsConnectedReductive.of_iso X.term.E.iso.symm (X.term.H.component X.term.l).reductive)
    Y.term.choice X.term.choice (Y.term.E.iso.symm ≪≫ L.models ≪≫ X.term.E.iso)
  rw [ratio, ratio, ha, ht]

theorem coeff_eq : Y.coeff Y.term.a = X.coeff L.image := by
  have ha := Y.term.slice.D.admissibleΔE_of_identity _
    ((Y.term.slice.D.mem_ΔEunipSupport_iff_part _).mp Y.term.a.property.1)
  have he := L.transport.stable W.solves L.invariant ⟨Y.term.l, Y.term.slice.descendant⟩
    Y.term.a.val ha
  unfold coeff
  rw [L.left, L.right]
  exact he

set_option maxHeartbeats 700000 in
theorem index_eq : X.term.slice.stableIndex L.image = k := by
  apply (D.B p).injective
  apply Subtype.ext
  change D.endoscopic ⟨p, X.term.slice.stableIndex L.image⟩ = D.endoscopic ⟨p, k⟩
  rw [X.term.slice.stableIndex_eval, Y.term.decomposition]
  ext f
  obtain ⟨v, hv, ht⟩ := L.germs f
  have hx := X.term.slice.R.transport_eval (E := X.term.slice.D.endoscopic L.image.val)
    (show X.term.slice.D.endoscopic L.image.val ∈ Set.range X.term.slice.D.stableUnip
      from ⟨L.image, rfl⟩) ht
  have hy := Y.term.slice.R.transport_eval (E := Y.term.slice.D.endoscopic Y.term.a.val)
    (show Y.term.slice.D.endoscopic Y.term.a.val ∈ Set.range Y.term.slice.D.stableUnip
      from ⟨Y.term.a, rfl⟩) hv
  exact hx.trans ((L.transport.basis.extended Y.term.a.val.1 Y.term.a.val.2 v).trans hy.symm)

end Comparison

/-- The common model compares all contributing lifts. Adjoining the
 semisimple part preserves extended ellipticity on this slice, and each
 resulting stable elliptic index has a contributing lift. -/
structure Common : Prop where
  compare : ∀ {k : D.delta p} (Y : P.LiftedIndex k), Nonempty (X.Comparison Y)
  elliptic : ∀ b : ↥X.term.slice.D.Δunip, b.val ∈ X.term.slice.C.ΔEell →
    (⟨p, X.term.slice.stableIndex b⟩ : D.ΔE) ∈ N.ΔEell
  lifts : ∀ {k : D.delta p} (hk : (⟨p, k⟩ : D.ΔE) ∈ N.Δell ∧ D.admissibleΔE ⟨p, k⟩),
    Nonempty (P.Lifts ⟨⟨p, k⟩, hk⟩)

namespace Common

variable {X} (H : X.Common)

include H in
theorem support (k : D.delta p) (hn : P.prediction ⟨p, k⟩ ≠ 0) :
    k ∈ X.term.slice.J.StableLabels D p := by
  obtain ⟨Y⟩ := lifted_of_prediction hn
  obtain ⟨L⟩ := H.compare Y
  rw [← X.term.slice.range_stableIndex]
  exact ⟨_, L.index_eq⟩

include H in
theorem lifted (b : ↥X.term.slice.D.Δunip) (hb : X.coeff b ≠ 0) :
    Nonempty (P.LiftedIndex (X.term.slice.stableIndex b)) := by
  have he : X.term.slice.C.EllipticInputs := W.elliptic X.term.mem
  have hm := ((geometricExpansion X.term.slice.C).2 he).1.2.2
    ⟨X.term.l, X.term.slice.descendant⟩ b.val hb
  have hs : X.term.slice.stableIndex b ∈ X.term.slice.J.StableLabels D p :=
    X.term.slice.range_stableIndex ▸ Set.mem_range_self b
  have ha := ((localization D).2.2 P.weyl).2.1
  have hk : (⟨p, X.term.slice.stableIndex b⟩ : D.ΔE) ∈ N.Δell ∧
      D.admissibleΔE ⟨p, X.term.slice.stableIndex b⟩ :=
    ⟨⟨H.elliptic b hm, hs.1⟩, (ha _).mpr ((ha ⟨p, j⟩).mp X.stable.2)⟩
  exact ⟨⟨hk, (H.lifts hk).some⟩⟩

include H hsc in
theorem on_slice (b : ↥X.term.slice.D.Δunip) :
    P.prediction ⟨p, X.term.slice.stableIndex b⟩ = X.ratio * X.coeff b := by
  by_cases h : Nonempty (P.LiftedIndex (X.term.slice.stableIndex b))
  · obtain ⟨Y⟩ := h
    obtain ⟨L⟩ := H.compare Y
    have hi : L.image = b := X.term.slice.stableIndex_injective hsc L.index_eq
    rw [Y.prediction_eq hsc, L.ratio_eq, L.coeff_eq, hi]
  · have hz : P.prediction ⟨p, X.term.slice.stableIndex b⟩ = 0 :=
      by_contra fun hn => h (lifted_of_prediction hn)
    have hb : X.coeff b = 0 := by_contra fun hn => h (H.lifted b hn)
    rw [hz, hb, mul_zero]

include H hsc in
theorem finite : (Function.support fun k : D.delta p => P.prediction ⟨p, k⟩).Finite :=
  X.term.slice.finite_on_slice _ X.ratio (H.on_slice hsc) H.support

include H hsc in
/-- Formula (6.3) for the proposed stable contribution of a quasi-split
 group, before inversion. -/
theorem supplement_eq (i : D.gamma p) :
    P.supplement ⟨p, i⟩ = ∑ᶠ b : ↥X.term.slice.D.Δunip,
      X.ratio * X.coeff b * D.transfer ⟨p, X.term.slice.stableIndex b⟩ ⟨p, i⟩ :=
  X.term.slice.sum_on_slice hsc (fun k => P.prediction ⟨p, k⟩) X.ratio
    (H.on_slice hsc) H.support (fun k => D.transfer ⟨p, k⟩ ⟨p, i⟩)

end Common
end LiftedIndex
end Langlands.Stabilization.Geometric.Descent.TrivialQuotient.PlainStableRows
