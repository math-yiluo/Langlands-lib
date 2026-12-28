import Langlands.Stabilization.Descent.DescentRefinement
import Langlands.Stabilization.Descent.DescentAssembly

/-! # The fibres J(H) of VII.5.3 and the sum in VII.5.9 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement DescentAssembly
open scoped Classical

universe u v w

namespace DescentRefinement.Expansion

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  (E : Expansion F V)

/-- The two additional restrictions imposed in VII.5.3. -/
def eligible (j : E.Index) (y : Stab (E.B j)) : Prop :=
  (E.D (E.child j) y).model.Elliptic ∧ (E.R (E.child j).val).GoodLevel y

def FiniteClasses (x : Stab E.C) : Prop :=
  ∀ j, {y | E.norm j y = x ∧ E.eligible j y}.Finite

namespace Torus

variable {E} (L : E.Torus) (p : Pair E.C)

def admissible (t : L.T) : Set (Pair (E.B (L.q t))) :=
  {q | q ∈ lifts (E.H (E.child (L.q t)).val) (E.H E.i) (L.raw t) p ∧
    E.eligible (L.q t) q.classOf}

abbrev Triple := Σ t : L.T, ↥(L.admissible p t)

/-- One term with all three factors of VII.5.1(5). -/
def contribution (z : L.Triple p) : E.Space :=
  let j := L.q z.1
  let q := z.2.val
  (Nat.card (E.outer j) : ℂ) • E.weighted j
    (weight (E.H (E.child j).val) q • E.values j q.classOf)

variable [∀ t, Fintype (L.admissible p t)] {P : DescentPlaces F}
  {R : Finset P.D.Y} (Y : Family P V R) (π : L.Triple p → Y.H)

abbrev J (h : Y.H) := {z // π z = h}

def partialSum (h : Y.H) : E.Space :=
  (weight (E.H E.i) p)⁻¹ • ∑ z : L.J p Y π h, L.contribution p z.val

variable [Fintype (P.Profile V)]

/-- For each relevant local profile, identify the same global fibre with
the index set of the transfer factors in that row. -/
abbrev Rows := ∀ h, ∀ x : Y.Profiles h, L.J p Y π h ≃ (Y.row h x).J

/-- The individual comparison on p. 832 after the passage from the
simply connected group. -/
def Individual (e : L.Rows p Y π) (f : (E.S.input E.i).ordinary.Q) : Prop :=
  ∀ h (z : L.J p Y π h), L.contribution p z.val f =
    Y.C * (Y.o h).factor * ∑ x : Y.Profiles h,
      (Y.c x.val : ℂ) * ((Y.row h x).δ (e h x z) : ℂ) * (Y.o h).unipotent (Y.row h x).f

end Torus
end DescentRefinement.Expansion

/-- From the refined distribution to the local sum used in VII.8.1,
given the geometric projection to H and the comparison for each triple. -/
def DescentTriplesStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (L : E.Torus) (x : Stab E.C),
    (∀ i, ContinuousWeyl (E.P.data i).source) → E.FiniteClasses x →
    E.Supported x ∧ ∀ p ∈ (E.H E.i).fibre x,
      (∀ t, (L.admissible p t).Finite) ∧
      ∀ [∀ t, Fintype (L.admissible p t)] {P : DescentPlaces F} {R : Finset P.D.Y}
        (Y : Family.{v,w} P V R) (π : L.Triple p → Y.H),
        L.refined p = ∑ h, L.partialSum p Y π h ∧
        ∀ [Fintype (P.Profile V)] (e : L.Rows p Y π) (f : (E.S.input E.i).ordinary.Q),
          L.Individual p Y π e f →
          (∀ h, L.partialSum p Y π h f =
            (weight (E.H E.i) p)⁻¹ * Y.localSum h) ∧
          L.refined p f = (Nat.card (E.C.central p.mu) : ℂ)⁻¹ *
            (Nat.card ((E.H E.i).fix p) : ℂ)⁻¹ * ∑ h, Y.localSum h

end Langlands.Stabilization.Descent
