import Langlands.Stabilization.Geometric.Descent.SingleStable
import Langlands.Stabilization.Geometric.Descent.DerivedOrbit
import Langlands.Stabilization.Geometric.Descent.StableBoundedLift

/-! # Support of the plain stable expansion on bounded lifts -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.TrivialQuotient

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {G : GlobalKGroup F}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {T : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S T}
    {C : CoefficientFamilies.{0,0,0,0} D}

/-- The stable presentations at admissible stable elliptic labels for
 the trivial central datum. -/
structure PlainStableRows (W : M.Resolved) (C : CoefficientFamilies.{0,0,0,0} D) where
  quasi : G.toMultipleGroup.IsQuasiSplit
  weyl : (globalCharacter G).WeylConstant S
  mem : (⟨G, globalTorus G, globalCharacter G, S, T, D, C⟩ : CoefficientCase F) ∈ W.cases
  base : ∀ a : {a // a ∈ C.Δell ∧ D.admissibleΔE a}, StableBase (q := globalExtension G) D a.val
  data : ∀ a, StableSum W C (base a)

namespace PlainStableRows

variable (Y : PlainStableRows W C)

/-- The two stable inputs from Theorem 1.1. No central vanishing is imposed. -/
def Valid : Prop := (∀ a, SingleStable (Y.data a)) ∧
  ∀ e ∈ C.ΔEell, D.admissibleΔE e → ¬ CentralΔE (globalExtension G) D e →
    e ∉ C.Δell → C.bEll Y.quasi e = 0

/-- Only central unstable labels need to be excluded by the test. -/
def Test (D : DistributionBasis (globalCharacter G) S T) (f : T.space) : Prop :=
  f ∈ T.adm ∧ ∀ e, CentralΔE (globalExtension G) D e → e ∉ D.Δ → D.endoscopic e f = 0

variable {Y} {f : T.space} {e : D.ΔE}

theorem Valid.stable (h : Y.Valid) (hf : Test D f) (he : C.residualTerm elliptic f e ≠ 0) :
    e ∈ C.Δell ∧ D.admissibleΔE e := by
  have hv := right_ne_zero_of_mul he
  have ha := (((localization D).2.2 Y.weyl).2.1 e).mpr
    (PeriodTransfers.allowed_of_eval Y.weyl (D.B e.1 e.2) hf.1 hv)
  have hi : C.EllipticInputs := W.elliptic Y.mem
  have hel := ((geometricExpansion C).2 hi).1.2.2 Y.quasi e (left_ne_zero_of_mul he)
  refine ⟨?_, ha⟩
  by_contra hn
  by_cases hc : CentralΔE (globalExtension G) D e
  · exact hv (hf.2 e hc fun hs => hn ⟨hel, hs⟩)
  · exact left_ne_zero_of_mul he (h.2 e hel ha hc hn)

variable (Y) (a : {a // a ∈ C.Δell ∧ D.admissibleΔE a})

/-- A global class of (1.9) with nonzero indicator. -/
abbrev Lifts := {d : (Y.base a).Fibre // ((Y.data a).rep d).indicator ≠ 0}

abbrev term (d : Y.Lifts a) := (Y.data a).term d.val d.property

theorem bounded (d : Y.Lifts a) : BoundedOutside S ((Y.data a).rep d.val).image :=
  ((stableIndicator_ne_zero_iff _ _ _).mp d.property).2

theorem elliptic_lift (d : Y.Lifts a) : IsElliptic (G.component (Y.base a).i).reductive
    ((Y.data a).rep d.val).image := ((stableIndicator_ne_zero_iff _ _ _).mp d.property).1

def value (d : Y.Lifts a) (f : T.space) : ℂ :=
  let U := Y.term a d
  U.weight (Y.data a).choice * U.slice.C.bEll ⟨U.l, U.slice.descendant⟩ U.a.val * D.endoscopic a.val f

variable {Y a} (h : Y.Valid) (hsc : G.toMultipleGroup.SimplyConnectedDerived)

include hsc in
theorem subsingleton (Y : PlainStableRows W C) (a : {a // a ∈ C.Δell ∧ D.admissibleΔE a}) :
    Subsingleton (Y.base a).Fibre := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  exact stableFibre_subsingleton semisimpleCentralizer ⟨_, T.arch w⟩ hsc

include h hsc in
theorem residual_eq (d : Y.Lifts a) (f : T.space) :
    C.residualTerm elliptic f a.val = Y.value a d f := by
  have hS : S.Nonempty := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    exact ⟨_, T.arch w⟩
  have hd := (singleStable_iff (Y.data a) hsc).mp (h.1 a)
  exact congrArg (· * D.endoscopic a.val f)
    (((Y.data a).descent_iff_of_nonzero hS hsc d.val d.property).mp hd)

include h in
/-- This also covers a nonempty fibre on which all indicators vanish. -/
theorem zero_of_no_contributing (a : {a // a ∈ C.Δell ∧ D.admissibleΔE a})
    (hn : IsEmpty (Y.Lifts a)) : C.bEll Y.quasi a.val = 0 := by
  refine (h.1 a).trans (finsum_eq_zero_of_forall_eq_zero ?_)
  intro d
  exact dite_eq_right (fun hd => hn.false ⟨d, hd⟩)

include h hsc in
theorem unique_lift (a : {a // a ∈ C.Δell ∧ D.admissibleΔE a})
    (he : C.residualTerm elliptic f a.val ≠ 0) : ∃! d : Y.Lifts a, Y.value a d f ≠ 0 := by
  have hs := subsingleton hsc Y a
  have ht : Nonempty (Y.Lifts a) := by
    by_contra! hempty
    exact left_ne_zero_of_mul he (zero_of_no_contributing h a hempty)
  obtain ⟨d⟩ := ht
  exact ⟨d, (residual_eq h hsc d f).symm.trans_ne he,
    fun b _ => Subtype.ext (hs.elim b.val d.val)⟩

include h hsc in
/-- Pointwise expansion of every nonzero extended summand. -/
theorem from_support (hf : Test D f) (he : C.residualTerm elliptic f e ≠ 0) :
    ∃ (ha : e ∈ C.Δell ∧ D.admissibleΔE e),
      ∃! d : Y.Lifts ⟨e, ha⟩, C.residualTerm elliptic f e = Y.value ⟨e, ha⟩ d f := by
  let a : {a // a ∈ C.Δell ∧ D.admissibleΔE a} := ⟨e, h.stable hf he⟩
  obtain ⟨d, _, _⟩ := unique_lift h hsc a he
  exact ⟨a.property, d, residual_eq h hsc d f,
    fun b _ => Subtype.ext ((subsingleton hsc Y a).elim b.val d.val)⟩

/-- Possible terms over a full extended label, with both stable admissibility
 and a contributing global lift built into the index. -/
abbrev Terms (Y : PlainStableRows W C) (e : D.ΔE) :=
  Σ ha : PLift (e ∈ C.Δell ∧ D.admissibleΔE e), Y.Lifts ⟨e, ha.down⟩

def summand (Y : PlainStableRows W C) (e : D.ΔE) (f : T.space) (i : Y.Terms e) : ℂ :=
  Y.value ⟨e, i.1.down⟩ i.2 f

include hsc in
theorem terms_subsingleton (Y : PlainStableRows W C) (e : D.ΔE) : Subsingleton (Y.Terms e) := by
  constructor
  rintro ⟨⟨ha⟩, d⟩ ⟨⟨hb⟩, d'⟩
  exact congrArg (Sigma.mk (PLift.up ha))
    (Subtype.ext ((subsingleton hsc Y ⟨e, ha⟩).elim d.val d'.val))

include h hsc in
theorem expand (hf : Test D f) (e : D.ΔE) :
    C.residualTerm elliptic f e = ∑ᶠ i, Y.summand e f i := by
  have hs := terms_subsingleton hsc Y e
  by_cases ht : Nonempty (Y.Terms e)
  · obtain ⟨i⟩ := ht
    rw [finsum_eq_single _ i fun j hj => (hj (hs.elim j i)).elim]
    exact residual_eq h hsc i.2 f
  · have he : C.residualTerm elliptic f e = 0 := by
      by_contra hn
      obtain ⟨ha, d, _, _⟩ := from_support h hsc hf hn
      exact ht ⟨⟨⟨ha⟩, d⟩⟩
    have : IsEmpty (Y.Terms e) := not_nonempty_iff.mp ht
    rw [he, finsum_of_isEmpty]

end PlainStableRows
end Langlands.Stabilization.Geometric.Descent.TrivialQuotient
