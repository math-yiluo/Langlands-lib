import Langlands.Stabilization.Geometric.Descent.ProperClass

/-! # Matching global orbit entries in a common descendant -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ} {ha : A ∈ W.cases}

namespace Model

variable {x y : ↥(properRows A a)} (X : Model ha x) (d : X.Lifts)
    (Y : Model ha y) (e : Y.Lifts)

abbrev centralizer := identityComponent (fullCentralizer
  ((aux x).base.component ((aux x).extension.index X.B.i)).reductive (X.Y.rep d.val).image).group

theorem reductive : IsConnectedReductive (X.centralizer d) :=
  (semisimpleCentralizer F _ ((aux x).base.component ((aux x).extension.index X.B.i)).reductive _
    ((((aux x).base.component ((aux x).extension.index X.B.i)).semisimple_iff _).mp
      (X.Y.rep d.val).matchesAt.1)).1

/-- Compare the descendant of a row with a fixed model at its global
 class. The identification preserves the actual auxiliary Jordan pair. -/
structure Match where
  models : X.centralizer d ≅ Y.centralizer e
  components : X.components d ≃* Y.components e
  transport : EllipticTransport M (X.row d).slice.D (Y.row e).slice.D
  left : (X.row d).slice.C = transport.left W.b
  right : (Y.row e).slice.C = transport.right W.b
  invariant : ∀ v ∈ (X.row d).slice.U.adm, (transport.left W.b).invariantForm .elliptic v =
    (transport.right W.b).invariantForm .elliptic (transport.basis.test v)
  unipotent : ∀ u : ↥(X.row d).indices,
    transport.basis.endoscopic u.val.val ∈ (Y.row e).slice.D.Δunip
  jordan : ∀ u : ↥(X.row d).indices,
    Y.pair e ⟨_, unipotent u⟩ = X.pair d u.val

namespace Match

variable {X Y d e} (L : X.Match d Y e)

/-- A label of the global orbit as an element of the common unipotent basis. -/
def image : ↥(X.row d).indices ↪ Y.Unipotent e where
  toFun u := ⟨_, L.unipotent u⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (L.transport.basis.endoscopic.injective
    (congrArg Subtype.val h)))

theorem original (u : ↥(X.row d).indices) : Y.pair e (L.image u) = x.val.val.1 :=
  (L.jordan u).trans (X.pair_eq d u)

theorem value_eq (u : ↥(X.row d).indices) : X.value d u.val = Y.value e (L.image u) := by
  have hu := (X.row d).slice.D.admissibleΔE_of_identity _
    (((X.row d).slice.D.mem_ΔEunipSupport_iff_part _).mp u.val.property.1)
  have he := L.transport.stable W.solves L.invariant ⟨(X.row d).l, (X.row d).slice.descendant⟩
    u.val.val hu
  unfold value
  rw [L.left, L.right]
  exact he

theorem summand_eq {i : A.G.Index} (b : Choice F (A.G.component i).G) (u : ↥(X.row d).indices) :
    X.summand d b u = Y.classTerm e b (L.image u) := by
  have hk := congrArg Sigma.fst (L.original u)
  change y.val.val.1.1 = x.val.val.1.1 at hk
  have hout : Nat.card (Out y) = Nat.card (Out x) := by
    unfold Out
    rw [hk]
  have ht := tamagawaFactor_iso (X.reductive d) (Y.reductive e) (X.neutral d) (Y.neutral e) L.models
  have hc : Nat.card (X.components d) = Nat.card (Y.components e) :=
    Nat.card_congr L.components.toEquiv
  rw [← X.classTerm_eq d b u]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·)
          (congrArg (fun n : ℕ => (n : ℂ)⁻¹ * (tamagawaFactor b : ℂ)) hout.symm)
          (congrArg (fun t : ℚ => (t : ℂ)⁻¹) ht))
        (congrArg (fun n : ℕ => (n : ℂ)⁻¹) hc))
      (L.value_eq u))
    (congrArg (factor (A := A) a) (L.jordan u).symm)

end Match
end Model

variable (X : ∀ x : ↥(properRows A a), Model ha x)

abbrev Lift := Σ x, (X x).Lifts

abbrev Entry := Σ t : Lift X, ↥((X t.1).row t.2).indices

def key (t : Lift X) := (X t.1).globalClass t.2

abbrev Classes := ↥(Set.range (key X))

def classOf (t : Lift X) : Classes X := ⟨key X t, Set.mem_range_self _⟩

/-- Select one of the presentations of the given global class. -/
def anchor (c : Classes X) : Lift X := c.property.choose

theorem key_anchor (c : Classes X) : key X (anchor X c) = c.val := c.property.choose_spec

abbrev Labels (c : Classes X) := (X (anchor X c).1).Unipotent (anchor X c).2

abbrev Target := Σ c : Classes X, Labels X c

/-- Compare every row lift with the chosen presentation of its class. -/
abbrev Matches := ∀ t : Lift X, (X t.1).Match t.2 (X (anchor X (classOf X t)).1)
  (anchor X (classOf X t)).2

variable {X} (L : Matches X)

def regroup (z : Entry X) : Target X := ⟨classOf X z.1, (L z.1).image z.2⟩

def originalPair (z : Target X) := (X (anchor X z.1).1).pair (anchor X z.1).2 z.2

theorem originalPair_regroup (z : Entry X) : originalPair (regroup L z) = z.1.1.val.val.1 :=
  (L z.1).original z.2

private theorem injective_sigma {I J T : Type*} {U : I → Type*} {V : J → Type*}
    (f : I → J) (g : ∀ i, U i ↪ V (f i))
    (s : I → T) (hs : Function.Injective s) (r : (Σ k, V k) → T)
    (hr : ∀ i u, r ⟨f i, g i u⟩ = s i) :
    Function.Injective (fun z : Σ i, U i => (⟨f z.1, g z.1 z.2⟩ : Σ k, V k)) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have hij := hs ((hr i u).symm.trans ((congrArg r h).trans (hr j v)))
  subst j
  have huv : u = v := (g i).injective (eq_of_heq (Sigma.mk.inj h).2)
  subst v
  rfl

private def tag (t : Lift X) := (t.1.val.val.1, key X t)

private theorem tag_injective : Function.Injective (tag (X := X)) := by
  rintro ⟨x, d⟩ ⟨y, e⟩ h
  have hp := congrArg Prod.fst h
  have hxy : x = y := ProperRow.ext hp
  subst y
  have he := congrArg Prod.snd h
  have hk : d = e := (X x).globalClass_injective he
  subst e
  rfl

/-- Recover the row from the auxiliary pair, then the lift from the
 global class, and finally the orbit index from the basis transport. -/
theorem regroup_injective : Function.Injective (regroup L) := by
  refine injective_sigma (U := fun t : Lift X => ↥((X t.1).row t.2).indices) (V := Labels X)
    (classOf X) (fun t => (L t).image) tag tag_injective
    (fun z => (originalPair z, z.1.val)) ?_
  exact fun t u => Prod.ext ((L t).original u) rfl

variable {i : A.G.Index} (b : Choice F (A.G.component i).G)

def totalTerm (z : Target X) := (X (anchor X z.1).1).classTerm (anchor X z.1).2 b z.2

theorem totalTerm_regroup (z : Entry X) :
    totalTerm b (regroup L z) = (X z.1.1).summand z.1.2 b z.2 :=
  ((L z.1).summand_eq b z.2).symm

end Langlands.Stabilization.Geometric.Descent.ProperRow
