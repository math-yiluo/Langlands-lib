import Langlands.Stabilization.Geometric.Descent.ProperDescent
import Langlands.Stabilization.Geometric.Descent.StableJordanIndex

/-! # Global classes and stable transfer indices for the proper sum -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ}
    {ha : A ∈ W.cases} {x : ↥(properRows A a)}

/-- Transfer of a stable auxiliary label to this ordinary coordinate.
 An irrelevant pair has zero transfer. -/
def factor (a : A.D.Γ) (y : A.C.proper.Pair) : ℂ :=
  match (A.C.proper.aux y.1).image y.2 with
  | some e => A.D.transfer e a
  | none => 0

theorem factor_eq (x : ↥(properRows A a)) : factor (A := A) a x.val.val.1 = transfer x := by
  unfold factor
  rw [x.val.property]

theorem ext {y : ↥(properRows A a)} (h : x.val.val.1 = y.val.val.1) : x = y := by
  have hx := x.val.property
  rw [h, y.val.property] at hx
  exact Subtype.ext (Subtype.ext (Prod.ext h (eq_of_heq (Sigma.mk.inj (Option.some.inj hx.symm)).2)))

/-- A global datum, a component of its base group and a set of rational
 points there. Below the point sets are actual global stable classes. -/
abbrev ClassSpace (A : CoefficientCase.{0,0,0,0} F) :=
  Σ e : A.C.proper.reps.Index, Σ i : (A.C.proper.aux e).base.Index,
    Set ((A.C.proper.aux e).base.component i).points

namespace Model

variable (X : Model ha x) (d : X.Lifts)

def globalClass : ClassSpace A :=
  ⟨x.val.val.1.1, (aux x).extension.index X.B.i, d.val.val⟩

include d in
theorem globalClass_spec :
    IsElliptic ((aux x).base.component ((aux x).extension.index X.B.i)).reductive
      (X.Y.rep d.val).image ∧ BoundedOutside A.V (X.Y.rep d.val).image ∧
    d.val.val = {s | StableConjugate
      ((aux x).base.component ((aux x).extension.index X.B.i)).reductive (X.Y.rep d.val).image s} := by
  have h := (stableIndicator_ne_zero_iff _ _ _).mp d.property
  exact ⟨h.1, h.2, (X.Y.rep d.val).represents⟩

theorem globalClass_injective : Function.Injective X.globalClass := by
  intro b c h
  exact Subtype.ext (Subtype.ext (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2))

private def relabel {S : Finset (Place F)} {L K : StableLeviLabel.{0,0,0,0} F S}
    (h : L = K) : ↥L.B.D.Δ → ↥K.B.D.Δ := h ▸ id

private theorem relabel_self {S : Finset (Place F)} {L K : StableLeviLabel.{0,0,0,0} F S}
    (h : L = K) : relabel h L.δ = K.δ := by
  subst K
  rfl

abbrev Unipotent := ↥(X.row d).slice.D.Δunip

/-- Adjoin the semisimple part in the auxiliary stable basis. -/
def jordan (u : X.Unipotent d) : ↥X.D.Δ :=
  let Y := (X.row d).slice
  let k := Y.stableIndex u
  have hk : k ∈ Y.J.StableLabels X.D X.e.1 := Y.range_stableIndex ▸ Set.mem_range_self u
  ⟨⟨X.e.1, k⟩, hk.1⟩

/-- Return to the precise auxiliary in the original §7 fibre. -/
def pair (u : X.Unipotent d) : A.C.proper.Pair :=
  ⟨x.val.val.1.1, relabel X.identifies (X.jordan d u)⟩

theorem jordan_eq (u : ↥(X.row d).indices) : X.jordan d u.val = ⟨X.e, X.B.stable⟩ := by
  have he := ((X.row d).slice.stableIndex_eval u.val).trans ((X.row d).stable_eq u)
  have hi : (X.row d).slice.stableIndex u.val = X.e.2 :=
    (X.D.B X.e.1).injective (Subtype.ext he)
  exact Subtype.ext (congrArg (Sigma.mk X.e.1) hi)

theorem pair_eq (u : ↥(X.row d).indices) : X.pair d u.val = x.val.val.1 := by
  unfold pair
  rw [X.jordan_eq d u]
  exact congrArg (Sigma.mk x.val.val.1.1) (relabel_self X.identifies)

def value (u : X.Unipotent d) : ℂ :=
  (X.row d).slice.C.bEll ⟨(X.row d).l, (X.row d).slice.descendant⟩ u.val

variable {i : A.G.Index} (b : Choice F (A.G.component i).G)

/-- The term of (6.2) for any stable unipotent label of this descendant. -/
def classTerm (u : X.Unipotent d) : ℂ :=
  (Nat.card (Out x) : ℂ)⁻¹ * (tamagawaFactor b : ℂ) * (tamagawaFactor (X.neutral d) : ℂ)⁻¹ *
    (Nat.card (X.components d) : ℂ)⁻¹ * X.value d u * factor (A := A) a (X.pair d u)

theorem classTerm_eq (u : ↥(X.row d).indices) : X.classTerm d b u.val = X.summand d b u := by
  rw [classTerm, X.pair_eq d u, factor_eq]
  rfl

theorem finite_classTerm : (Function.support (X.classTerm d b)).Finite := by
  apply (finite_unipotent_coefficients (X.row d).slice.C
    ⟨(X.row d).l, (X.row d).slice.descendant⟩).subset
  intro u hu
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hu)

theorem support_classTerm (u : X.Unipotent d) (h : X.classTerm d b u ≠ 0) :
    u.val ∈ (X.row d).slice.C.Δell ∧ factor (A := A) a (X.pair d u) ≠ 0 := by
  have hi : (X.row d).slice.C.EllipticInputs := W.elliptic (X.row d).mem
  exact ⟨⟨((geometricExpansion (X.row d).slice.C).2 hi).1.2.2
    ⟨(X.row d).l, (X.row d).slice.descendant⟩ u.val
    (right_ne_zero_of_mul (left_ne_zero_of_mul h)), u.property.2⟩, right_ne_zero_of_mul h⟩

end Model
end Langlands.Stabilization.Geometric.Descent.ProperRow
