import Langlands.Stabilization.Descent.DescentTriples

/-! # Weyl transport of the endoscopic parameter change before chamber adjustment -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement

universe u

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}

/-- Alignment at the level of pairs, before passing to stable classes. -/
structure RawAlignment (K : E.Torus) (t : K.T) where
  change : Change (E.B (K.q t)) E.C
  endoscopic : change.IsEndoscopic
  raw : K.raw t = change.onPair

/-- VII.1.7 on the family summands, with the identity on the additional term. -/
def original (E : Expansion.{u} F V) : (j : E.Index) → Change (E.B j) E.C
  | .inl j => E.P.norm E.i j
  | .inr _ =>
    { restrict := MonoidHom.id _
      continuous := continuous_id
      torus := id
      weyl := MonoidHom.id _
      injective := Function.injective_id
      shift := fun _ => 1
      locallyConstant := IsLocallyConstant.one
      cocycle := by simp
      weylAct := by intros; rfl
      galAct := by intro σ m; simp; rfl
      twist := by intro σ w; simp; rfl
      central := by exact fun _ _ h => h }

/-- Weyl transport without any centralizer factor. -/
def Moved {C : Coordinates F} (w : C.W) (p q : Pair C) : Prop :=
  q.mu = C.act w p.mu ∧ ∀ σ, q.omega σ = w * p.omega σ * C.gal σ w⁻¹

/-- Transport the entire change of coordinates at a given representative. -/
structure Transport (E : Expansion.{u} F V) (j : E.Index) (w : E.C.W) where
  change : Change (E.B j) E.C
  endoscopic : change.IsEndoscopic
  torus : ∀ m, change.torus m = E.C.act w ((original E j).torus m)
  weyl : ∀ b, change.weyl b = w * (original E j).weyl b * w⁻¹
  shift : ∀ σ, change.shift σ = w * (original E j).shift σ * E.C.gal σ w⁻¹
  compatible : ∀ p, (change.onPair p).classOf = E.norm j p.classOf

/-- Choose the raw maps when forming the torus expansion. All other data
of the expansion are retained. -/
def install (K : E.Torus) (w : K.T → E.C.W) (r : ∀ t, Transport E (K.q t) (w t)) : E.Torus :=
  { K with raw := fun t => (r t).change.onPair, compatible := fun t => (r t).compatible }

/-- The alignment for the installed maps is definitional. -/
def installed (K : E.Torus) (w : K.T → E.C.W) (r : ∀ t, Transport E (K.q t) (w t)) (t : K.T) :
    RawAlignment (install K w r) t :=
  ⟨(r t).change, (r t).endoscopic, rfl⟩

/-- Coordinates relative to one base point above each forgetful index. -/
def Representatives (K : E.Torus) (b : E.Index → K.T) (w : K.T → E.C.W) : Prop :=
  letI := K.act
  (∀ j, K.q (b j) = j ∧ w (b j) = 1) ∧ ∀ t, w t • b (K.q t) = t

end DescentGeometry

open DescentGeometry

/-- Existence of transported changes, change of representative, and a
criterion on the actual raw pairs of an already chosen torus expansion. -/
def DescentRawTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (E : Expansion.{u} F V),
    ContinuousWeyl E.C →
    (∀ j w, Nonempty (Transport E j w)) ∧
    (∀ j w w' (r : Transport E j w) (r' : Transport E j w') (p : Pair (E.B j)),
      Moved (w' * w⁻¹) (r.change.onPair p) (r'.change.onPair p)) ∧
    ∀ K : E.Torus, (∃ b w, Representatives K b w) ∧
      ∀ (t : K.T) (w : E.C.W),
        (∀ p, Moved w ((original E (K.q t)).onPair p) (K.raw t p)) ↔
          ∃ r : Transport E (K.q t) w, ∃ a : RawAlignment K t, a.change = r.change

end Langlands.Stabilization.Descent
