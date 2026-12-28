import Langlands.Stabilization.Descent.DescentTriples
import Langlands.Stabilization.Descent.NonstandardSubstitution
import Langlands.Stabilization.Descent.TamagawaIndex

/-! # The transfer calculation for a single triple in MW VII.5.8–5.9 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement DescentAssembly Filter
open Endoscopy.Weighted.OrbitalGerm
open scoped Classical

universe u v w z

namespace DescentIndividual

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  (E : Expansion.{u} F V)

def coefficient : E.Index → ℚ
  | .inl j => Coefficient.mwCoefficient (E.family.term j).globalData
  | .inr _ => 1

/-- The transferred evaluation before inserting the coefficient. -/
def transfer : (j : E.Index) → (E.S.input E.i).ordinary.Q →
    (E.S.input (E.child j).val).ordinary.Q
  | .inl j => fun f => (E.S.input (E.S.child E.i j).val).lift.val
      ((E.family.term j).transfer f)
  | .inr _ => id

variable {E} {P : DescentPlaces F} {R : Finset P.D.Y} (Y : Family.{v,w} P V R)
  (h : Y.H) {M : Nonstandard.Presentations.{z}} (r : M.Row V)

abbrev Relevant (a : V) := {d : P.Local a.val // d ∈ Y.A h a.val}

/-- The stable test on the simply connected cover, its identity germ,
and a finite sum of products of local regular evaluations. -/
structure Product where
  near : Filter r.model.U.input.stable.Index
  finite : ∀ a, Fintype (Relevant Y h a)
  pull : (Y.o h).group.stable.Q →ₗ[ℂ] r.model.U.input.stable.Q
  D : Dist r.model.U.input.stable
  J : Type
  [terms : Fintype J]
  left : r.model.U.input.stable.Index → J → V → ℂ
  right : r.model.U.input.stable.Index → J → (a : V) → Relevant Y h a → ℂ
  c : ∀ a, Relevant Y h a → ℂ
  δ : ∀ a, Relevant Y h a → ℂˣ

namespace Product

attribute [instance] terms

variable {Y h r} (B : Product Y h r)

def entry (x : Y.Profiles h) (a : V) : Relevant Y h a := ⟨x.val a, x.property a⟩

/-- Local comparison and factorization of the three products on p. 832. -/
def Laws (j : ∀ x : Y.Profiles h, (Y.row h x).J) : Prop :=
  let A := r.model.U.input.stable
  let _ := B.finite
  B.D ∈ geometricAt A B.near ∧
  (B.D.comp A.classOf).comp r.model.U.input.ordinary.classOf = r.model.C.value r.model.D.dg ∧
  B.D.comp B.pull = (↑(Y.o h).τ : ℂ)⁻¹ • (Y.o h).unipotent ∧
  (∀ x : Y.Profiles h, (Y.c x.val : ℂ) = ∏ a, B.c a (entry x a)) ∧
  (∀ x : Y.Profiles h, (Y.row h x).δ (j x) = ∏ a, B.δ a (entry x a)) ∧
  ∀ᶠ i in B.near,
    A.eval i (A.classOf (r.model.U.input.ordinary.classOf r.tests.val.1)) =
      ∑ b, ∏ a, B.left i b a ∧
    (∀ x : Y.Profiles h, A.eval i (B.pull (Y.row h x).f) =
      ∑ b, ∏ a, B.right i b a (entry x a)) ∧
    ∀ b a, B.left i b a =
      ∑ d, B.c a d * (B.δ a d : ℂ) * B.right i b a d

end Product

/-- Numerical inputs before the cancellation on p. 830. The common
volume is the covolume after identifying the two split lattices.
The source of the nonstandard row is the simply connected cover of H. -/
def Factors (L : E.Torus) (p : Pair E.C) (t : L.Triple p)
    (f : (E.S.input E.i).ordinary.Q) : Prop :=
  let j := L.q t.1
  let q := t.2.val
  let K := E.H (E.child j).val
  Nonempty ((E.B j).central q.mu ≃ (Y.o h).weyl) ∧
  ∃ (det τ vol τ' : ℝ) (n k : ℕ), τ' ≠ 0 ∧
    Y.C = Tamagawa.descentConstant det τ vol n k ∧
    (coefficient E j : ℝ) * Nat.card (E.outer j) =
      det⁻¹ * τ * τ'⁻¹ * (n : ℝ)⁻¹ * k ∧
    E.values j q.classOf (transfer E j f) =
      (↑(τ' * vol⁻¹) : ℂ) * (Nat.card (K.fix q) : ℂ)⁻¹ * r.second

end DescentIndividual

open DescentIndividual

/-- From VII.5.8 and the local formulas to the individual comparison
before summation over J(H). The induction hypothesis is global and strict. -/
def DescentIndividualStatement : Prop :=
  Nonstandard.NonstandardSubstitutionStatement.{z} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (L : E.Torus) (p : Pair E.C)
    {P : DescentPlaces F} [Fintype (P.Profile V)] {R : Finset P.D.Y}
    (Y : Family.{v,w} P V R) (π : L.Triple p → Y.H) (e : L.Rows p Y π)
    (f : (E.S.input E.i).ordinary.Q) (M : Nonstandard.Presentations.{z}),
    M.Below (E.S.input E.i).X.dimSC →
    (∀ h (t : L.J p Y π h), ∃ (r : M.Row V) (B : Product Y h r),
      Nonstandard.inductionBound r.T < (E.S.input E.i).X.dimSC ∧
      Factors Y h r L p t.val f ∧ B.Laws (fun x => e h x t)) →
    L.Individual p Y π e f

end Langlands.Stabilization.Descent
