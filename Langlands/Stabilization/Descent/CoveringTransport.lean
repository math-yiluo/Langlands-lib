import Langlands.Stabilization.Descent.CoveringNormalization
import Langlands.Stabilization.Descent.DescentInvariant
import Mathlib.Algebra.Lie.Solvable

/-! # Changes of representatives and simply connected arguments in descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement Filter
open Endoscopy.SimultaneousTransfer Endoscopy.TwistedConjugacy
open CoveringComponents CoveringNormalization DescentIndividual.Product
open scoped Classical RestrictedProduct

universe u v w z

namespace CoveringTransport

/-- The auxiliary central character kills brackets and the arguments
come by a Lie morphism from a perfect algebra. At a finite place the
functional can simply be taken to be zero. -/
def SimplyConnected (D : DescentGerm.{0}) : Prop :=
  D.b = 0 ∨ ∃ (A H : Type) (_ : LieRing A) (_ : LieRing H) (_ : LieAlgebra ℝ A)
    (_ : LieAlgebra ℝ H) (ι : A →ₗ⁅ℝ⁆ H) (π : H →ₗ[ℝ] D.E),
    LieAlgebra.derivedSeries ℝ A 1 = ⊤ ∧ (∀ x y : H, D.b (π ⁅x, y⁆) = 0) ∧
    ∀ᶠ x in D.l, ∃ y : A, D.Y x = π (ι y)

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C}
  {B : DescentComparison.Data.{u,v,w,z} L p} {h : B.Y.H}
  (S S' : Section B.P V) (x : B.Y.Profiles h)

/-- Decompose the change of transporters into an admissible inner element
and a rational element. `χ` is the pullback of the adjoint character on
those inner elements. `c` allows a further renormalization of descent. -/
structure Move where
  group : ∀ a : V, Subgroup (B.P.E a.val).j.range
  χ : ∀ a, group a →* ℂˣ
  i : ∀ a, group a
  g : ∀ a : V, fixedGroup (B.P.Δ a.val) (B.P.H a.val)
  relation : ∀ a, (S'.rep a (x.val a)).val = (i a).val.val * (S.rep a (x.val a)).val * (g a).val
  points : ∀ a : V, fixedGroup (B.P.Δ a.val) (B.P.H a.val) ≃* B.Y.G a.val
  c : V → ℂˣ

namespace Move

variable {S S' x} (M : Move S S' x)

def inner (a : V) : ℂˣ := M.χ a (M.i a)

def rational (a : V) : ℂˣ :=
  B.Y.ω (RestrictedProduct.mulSingle B.Y.K a.val (M.points a (M.g a)))

def scalars : ℂˣ := (∏ a, M.c a) * (∏ a, M.inner a)⁻¹ * (∏ a, M.rational a)⁻¹

/-- The two local transformation rules on corresponding regular tuples,
allowing distinct archimedean exponential corrections. -/
def Covariance (K K' : Constants B) : Prop :=
  ∀ (t : L.J p B.Y B.π h) (a : V), (K.atRep S t a (entry x a)).Change
    (K'.atRep S' t a (entry x a)) (M.rational a) (M.c a * (M.inner a)⁻¹)

end Move

/-- The actual transfer at this profile and a matching presentation of its
replacement. Both maps have values in the stable quotient of the occurrence. -/
structure TestsAt where
  A : Tests.{0,0}
  A₀ : Tests.{0,0}
  new : Matching A (B.Y.o h).group.stable
  old : Matching A₀ (B.Y.o h).group.stable
  rows : DescentRows new old
  T : A.Q →ₗ[ℂ] (B.Y.o h).group.stable.Q
  T₀ : A₀.Q →ₗ[ℂ] (B.Y.o h).group.stable.Q
  transfer : new.IsTransfer T
  transfer₀ : old.IsTransfer T₀
  determines : old.Determines
  f : A.Test
  f₀ : A₀.Test
  original : T₀ (A₀.classOf f₀) = (B.Y.row h x).f

variable {x}

def TestsAt.replacement (W : TestsAt x) := W.T (W.A.classOf W.f)

def TestsAt.transported (C : Neutral B.P V) (K' : Constants B) (W : TestsAt x) :=
  let R := (data S' C K').Y.row h x
  { R with f := W.replacement }

end CoveringTransport

open CoveringTransport

/-- Remove the central exponential on the simply connected arguments,
and compare the actual occurrence weights and the sum over the whole row. -/
def CoveringTransportStatement : Prop :=
  CoveringComponentsStatement → DescentGermStatement.{0} → DescentRowsStatement.{0,0} →
  DescentInvariantStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C}
    {B : DescentComparison.Data.{u,v,w,z} L p} {h : B.Y.H}
    (S : Section B.P V) (C : Neutral B.P V) (K : Constants B),
    (∀ (t : L.J p B.Y B.π h) (a : V) (d : DescentIndividual.Relevant B.Y h a),
      let D := K.atRep S t a d
      let δ := K.delta S t a d
      SimplyConnected D → D.Law δ ∧ (∀ᶠ y in D.l, D.b (D.Y y) = 0) ∧
        ∀ᶠ y in D.l, D.twisted y = δ * D.descended y) ∧
    ∀ (S' : Section B.P V) (K' : Constants B) (x : B.Y.Profiles h) (M : Move S S' x),
      let Y := data S C K
      let Y' := data S' C K'
      Y'.Y.c x.val = Y.Y.c x.val ∧
      (∀ a : V, ∃ e : Neutral.stable (S.rep a (x.val a)) ≃* Neutral.stable (S'.rep a (x.val a)),
        (∀ k, (e k).val = (M.g a)⁻¹ * k.val * M.g a) ∧
          (C.connected (S.rep a (x.val a))).map e = C.connected (S'.rep a (x.val a))) ∧
      (∃ g : Πʳ a, [B.Y.G a, B.Y.K a], (∀ a : V, g a.val = M.points a (M.g a)) ∧
        (∀ a ∉ V, g a = 1) ∧ B.Y.ω g = ∏ a, M.rational a) ∧
      (M.Covariance K K' →
        (∀ t : L.J p B.Y B.π h, (Y'.Y.row h x).δ (Y'.rows h x t) * M.scalars =
          (Y.Y.row h x).δ (Y.rows h x t)) ∧
        ∀ W : TestsAt x, W.rows.Laws W.f W.f₀ (∏ a, M.c a) (∏ a, M.inner a) (∏ a, M.rational a) →
          W.replacement = (M.scalars : ℂ) • (Y.Y.row h x).f ∧
          (∀ t : L.J p B.Y B.π h,
            ((Y'.Y.row h x).δ (Y'.rows h x t) : ℂ) • W.replacement =
              ((Y.Y.row h x).δ (Y.rows h x t) : ℂ) • (Y.Y.row h x).f) ∧
          (W.transported S' C K').transfer = (Y.Y.row h x).transfer)

end Langlands.Stabilization.Descent
