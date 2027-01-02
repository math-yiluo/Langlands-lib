import Langlands.Stabilization.Descent.DescentRepresentatives

/-! # The rational component index on local descent classes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Endoscopy.TwistedConjugacy

namespace CoveringComponents

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  (P : DescentPlaces F)

abbrev Rep (a : V) := (P.E a.val).Y

def label (a : V) (y : Rep P a) : P.Local a.val := ⟨_, y, rfl⟩

/-- Representatives indexed by their actual local double classes. -/
structure Section (V : Finset (Place F)) where
  rep : ∀ a : V, P.Local a.val → Rep P a
  right : ∀ a d, label P a (rep a d) = d

/-- The geometric neutral subgroup inside the stable centralizer. -/
structure Neutral (V : Finset (Place F)) where
  N : ∀ a : V, Subgroup (P.E a.val).j.range
  normal : ∀ a, (N a).Normal
  finite : ∀ a, (N a).FiniteIndex

variable {P}

namespace Neutral

variable (C : Neutral P V)

/-- Rational points whose conjugates by the transporter lie in the geometric
stable centralizer. -/
def stable {a : V} (y : Rep P a) : Subgroup (fixedGroup (P.Δ a.val) (P.H a.val)) :=
  (P.E a.val).j.range.comap
    ((MulAut.conj y.val).toMonoidHom.comp (fixedGroup (P.Δ a.val) (P.H a.val)).subtype)

def intoStable {a : V} (y : Rep P a) : stable y →* (P.E a.val).j.range :=
  (((MulAut.conj y.val).toMonoidHom.comp
    (fixedGroup (P.Δ a.val) (P.H a.val)).subtype).comp (stable y).subtype).codRestrict
      _ (fun x => x.property)

def connected {a : V} (y : Rep P a) : Subgroup (stable y) := (C.N a).comap (intoStable y)

def localIndex {a : V} (y : Rep P a) : ℕ := (C.connected y).index

/-- Compute the index in the group of tuples, before factorization. -/
def degree (y : ∀ a : V, Rep P a) : ℕ :=
  (Subgroup.pi Set.univ (fun a => C.connected (y a))).index

def coefficient (S : Section P V) (x : P.Profile V) : ℝ :=
  (C.degree (fun a => S.rep a (x a)) : ℝ)⁻¹

end Neutral
end CoveringComponents

open CoveringComponents CoveringComponents.Neutral

/-- Rational conjugation identifies both subgroups under a change within a
local double class. The product formula uses these rational indices. -/
def CoveringComponentsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {P : DescentPlaces F} (C : Neutral P V),
    Nonempty (Section P V) ∧
    (∀ (a : V) (y : Rep P a), 0 < C.localIndex y) ∧
    (∀ (a : V) (y z : Rep P a), label P a y = label P a z →
      C.localIndex y = C.localIndex z ∧
      ∃ (i : (P.E a.val).j.range) (g : fixedGroup (P.Δ a.val) (P.H a.val))
        (e : stable y ≃* stable z),
        z.val = i.val * y.val * g.val ∧
        (∀ k, (e k).val = g⁻¹ * k.val * g) ∧ (C.connected y).map e = C.connected z) ∧
    (∀ y : ∀ a : V, Rep P a, C.degree y = ∏ a, C.localIndex (y a)) ∧
    (∀ (S : Section P V) (x : P.Profile V) (y : ∀ a : V, Rep P a),
      (∀ a, label P a (y a) = x a) →
      C.coefficient S x = (C.degree y : ℝ)⁻¹ ∧
      C.coefficient S x = ∏ a, (C.localIndex (y a) : ℝ)⁻¹)

end Langlands.Stabilization.Descent
