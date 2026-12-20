import Langlands.Endoscopy.GenericIntertwining.WeylProduct

/-! # Normalized left translations by Weyl lifts

Parabolics with a prescribed Levi subgroup, Weyl lifts transported to such
parabolics, the operators `ℓ = κ • L(w̃)` of AGIKMS §A.6, the identity of
transported representations attached to a product of lifts, and the
normalized operator `ℓ ∘ R` of the decomposition `R_P(w) = ℓ(w) ∘ R_{w⁻¹P'|P}`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A parabolic decomposition whose Levi factor is the prescribed subgroup `M`.
Every parabolic with Levi `M` (for instance `w̃⁻¹ P' w̃`) is presented this way,
so that representations of `M` induce to all of them without transport. -/
structure LeviParabolic (M : Subgroup G) where
  P : Subgroup G
  N : Subgroup G
  split : IsSemidirectDecomposition P M N
  closed : IsClosed (N : Set G)

/-- The underlying parabolic; its Levi field is `M` itself. -/
abbrev LeviParabolic.toParabolic {M : Subgroup G} (Q : LeviParabolic M) : Parabolic G :=
  ⟨Q.P, M, Q.N, Q.split, Q.closed⟩

/-- A parabolic regarded as one with its own Levi factor. -/
abbrev Parabolic.toLevi (D : Parabolic G) : LeviParabolic D.M :=
  ⟨D.P, D.N, D.split, D.closed⟩

variable {D E F : Parabolic G}

/-- The lift `x` conjugates the parabolic `Q` (Levi `D.M`) onto `Q'` (Levi `E.M`),
together with its unipotent radical. -/
structure Lift.Transports (x : Lift D E) (Q : LeviParabolic D.M) (Q' : LeviParabolic E.M) :
    Prop where
  parabolic : ∀ g : G, g ∈ Q.P ↔ x.rep * g * x.rep⁻¹ ∈ Q'.P
  radical : ∀ g : G, g ∈ Q.N ↔ x.rep * g * x.rep⁻¹ ∈ Q'.N

namespace Lift.Transports

variable {x : Lift D E} {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M}

/-- The conjugator from `Q` to `Q'` with representative `x.rep`. -/
def conjugator (h : x.Transports Q Q') : Conjugator Q.toParabolic Q'.toParabolic where
  rep := x.rep
  carries := x.carries
  parabolic := h.parabolic
  radical := h.radical

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- `ℓ = κ • L(x̃)` from `I_Q(π)` to `I_{Q'}(xπ)`, where `L(x̃) f (g) = f (x̃⁻¹ g)`. -/
def left (h : x.Transports Q Q') (π : Representation ℂ D.M V) (κ : ℂ) :
    (Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind (x.act π)) :=
  κ • (h.conjugator.left π).toIntertwiningMap

@[simp] theorem left_eval (h : x.Transports Q Q') (π : Representation ℂ D.M V) (κ : ℂ)
    (f : Q.toParabolic.sections π) (g : G) :
    Q'.toParabolic.eval (x.act π) (h.left π κ f) g = κ • Q.toParabolic.eval π f (x.rep⁻¹ * g) :=
  rfl

/-- The normalized operator `ℓ(x, π) ∘ R` from `I_D(π)` to `I_E(xπ)`, for an
operator `R : I_D(π) → I_Q(π)` between parabolics with the same Levi. -/
def normalized (h : x.Transports Q E.toLevi) (π : Representation ℂ D.M V) (κ : ℂ)
    (R : (D.ind π).IntertwiningMap (Q.toParabolic.ind π)) :
    (D.ind π).IntertwiningMap (E.ind (x.act π)) :=
  (h.left π κ).comp R

end Lift.Transports

namespace LiftProduct

variable {a : Lift D E} {b : Lift E F} {w : Lift D F} [NonarchimedeanGroup G]

/-- The equality `w.act π = b.act (a.act π)` of `LiftProduct.act` as an
equivalence that is the identity on the common carrier. -/
def cast (p : LiftProduct a b w) (π : Representation ℂ D.M V) :
    (b.act (a.act π)).Equiv (w.act π) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V) (fun m => by
    rw [p.act π]
    rfl)

@[simp] theorem cast_apply (p : LiftProduct a b w) (π : Representation ℂ D.M V) (v : V) :
    p.cast π v = v :=
  rfl

variable [LocallyCompactSpace G]

@[simp] theorem map_cast_eval (p : LiftProduct a b w) (π : Representation ℂ D.M V)
    {Q : LeviParabolic F.M} (f : Q.toParabolic.sections (b.act (a.act π))) (g : G) :
    Q.toParabolic.eval (w.act π) (Q.toParabolic.map (p.cast π) f) g =
      Q.toParabolic.eval (b.act (a.act π)) f g :=
  rfl

/-- The cocycle relation `ℓ(w₂w₁, π) = ℓ(w₂, w₁π) ∘ ℓ(w₁, π)` of AGIKMS Lemma A.6.1
for the scalars `κ₁, κ₂, κ` of `a`, `b` and `w` on the parabolics `Q → Q' → Q''`,
the two targets identified by `p.cast`. -/
def LeftCocycle (p : LiftProduct a b w) {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M}
    {Q'' : LeviParabolic F.M} (h₁ : a.Transports Q Q') (h₂ : b.Transports Q' Q'')
    (h : w.Transports Q Q'') (π : Representation ℂ D.M V) (κ₁ κ₂ κ : ℂ) : Prop :=
  h.left π κ =
    (Q''.toParabolic.map (p.cast π)).comp ((h₂.left (a.act π) κ₂).comp (h₁.left π κ₁))

end LiftProduct

end Langlands.Endoscopy.GenericIntertwining
