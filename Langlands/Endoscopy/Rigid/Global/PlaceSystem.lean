import Langlands.Endoscopy.Rigid.Global.DivisorLocalization

/-! # Chosen lifts in systems of places

An orbit for each base place with a distinguished lift, and comparison
along an inclusion of sets of base places. This implements the stabilizer
argument behind the transitions in Kaletha, *Global rigid inner forms*, §3.7.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData

universe u v w t w' t' w'' t''

/-- Positions over the base form single orbits, each with a distinguished lift. -/
structure PlaceSystem (Γ : Type u) [Group Γ] (V : Type v) (X : Type w) [MulAction Γ X] where
  base : X → V
  dot : V → X
  base_dot : ∀ v, base (dot v) = v
  base_smul : ∀ (σ : Γ) x, base (σ • x) = base x
  transitive : ∀ x, ∃ σ : Γ, σ • dot (base x) = x

namespace PlaceSystem

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X] {V' : Type t'} {X' : Type w'} [MulAction Γ X']
  {V'' : Type t''} {X'' : Type w''} [MulAction Γ X'']
  (P : PlaceSystem Γ V X) (Q : PlaceSystem Γ V' X') (C : CocharacterData Γ Y)

/-- The marked positions. -/
def chosen : Set X := Set.range P.dot

theorem separated (v : V) : IsSeparated Γ P.chosen (P.dot v) := by
  rintro _ ⟨w, rfl⟩ σ h
  have e := congrArg P.base h
  rw [P.base_smul, P.base_dot, P.base_dot] at e
  rw [e]

theorem hits_iff (x : X) (v : V) : (∃ σ : Γ, σ • x = P.dot v) ↔ P.base x = v := by
  constructor
  · rintro ⟨σ, h⟩
    rw [← P.base_smul σ x, h, P.base_dot]
  · intro h
    obtain ⟨σ, hσ⟩ := P.transitive x
    rw [h] at hσ
    exact ⟨σ⁻¹, by rw [← hσ, inv_smul_smul]⟩

open Classical in
/-- Express a position as a translate of the chosen lift, using the
identity at the chosen lift itself. -/
def representative (x : X) : Γ :=
  if x = P.dot (P.base x) then 1 else (P.transitive x).choose

theorem representative_dot (v : V) : P.representative (P.dot v) = 1 := by
  simp [representative, P.base_dot]

theorem representative_spec (x : X) : P.representative x • P.dot (P.base x) = x := by
  unfold representative
  split
  · rename_i h
    rw [one_smul, ← h]
  · exact (P.transitive x).choose_spec

/-- Lift each position using the same Galois element at the new level. -/
def lift (b : V → V') (x : X) : X' := P.representative x • Q.dot (b (P.base x))

theorem lift_dot (b : V → V') (v : V) : P.lift Q b (P.dot v) = Q.dot (b v) := by
  rw [lift, representative_dot, one_smul, base_dot]

/-- The action of every stabilizer element on coefficients can be realized
in the new stabilizer. -/
def Compatible (b : V → V') : Prop :=
  ∀ v (σ : Γ), σ • P.dot v = P.dot v →
    ∃ τ : Γ, τ • Q.dot (b v) = Q.dot (b v) ∧ C.act τ = C.act σ

/-- A lift preserves chosen positions and commutes with translation up to
the kernel of the representation. -/
structure IsLift (b : V → V') (s : X → X') : Prop where
  dot : ∀ v, s (P.dot v) = Q.dot (b v)
  respects : C.RespectsAction s

variable {P Q C} {b : V → V'} {s s' : X → X'}

theorem Compatible.isLift (h : P.Compatible Q C b) : P.IsLift Q C b (P.lift Q b) := by
  refine ⟨P.lift_dot Q b, fun σ x => ?_⟩
  let g := σ * P.representative x
  let r := P.representative (σ • x)
  have hg : g • P.dot (P.base x) = σ • x := by
    rw [show g = _ from rfl, mul_smul, representative_spec]
  have hr : r • P.dot (P.base x) = σ • x := by
    simpa only [P.base_smul] using P.representative_spec (σ • x)
  have he : (r⁻¹ * g) • P.dot (P.base x) = P.dot (P.base x) := by
    rw [mul_smul, hg, ← hr, inv_smul_smul]
  obtain ⟨τ, ht, ha⟩ := h _ _ he
  refine ⟨r * τ * g⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, ha, ← map_mul, mul_inv_cancel_left, ← map_mul,
      mul_inv_cancel, map_one]
  · rw [lift, lift, P.base_smul, ← mul_smul σ]
    change (r * τ * g⁻¹) • g • Q.dot (b (P.base x)) = r • Q.dot (b (P.base x))
    rw [mul_smul, inv_smul_smul, mul_smul, ht]

namespace IsLift

theorem mapsTo (h : P.IsLift Q C b s) : Set.MapsTo s P.chosen Q.chosen := by
  rintro _ ⟨v, rfl⟩
  exact ⟨b v, (h.dot v).symm⟩

theorem base (h : P.IsLift Q C b s) (x : X) : Q.base (s x) = b (P.base x) := by
  obtain ⟨σ, hσ⟩ := P.transitive x
  obtain ⟨κ, _, he⟩ := h.respects σ (P.dot (P.base x))
  rw [hσ, h.dot] at he
  rw [← he, Q.base_smul, Q.base_smul, Q.base_dot]

theorem reflect (h : P.IsLift Q C b s) (hb : Function.Injective b) (v : V) (x : X)
    (hx : ∃ σ : Γ, σ • s x = s (P.dot v)) : ∃ σ : Γ, σ • x = P.dot v := by
  rw [h.dot, Q.hits_iff, h.base] at hx
  exact (P.hits_iff x v).mpr (hb hx)

theorem sameFiber (h : P.IsLift Q C b s) (h' : P.IsLift Q C b s') (x : X) :
    C.SameFiber (s x) (s' x) := by
  obtain ⟨σ, hσ⟩ := P.transitive x
  obtain ⟨κ, hk, e⟩ := h.respects σ (P.dot (P.base x))
  obtain ⟨τ, ht, e'⟩ := h'.respects σ (P.dot (P.base x))
  rw [hσ, h.dot] at e
  rw [hσ, h'.dot] at e'
  refine ⟨τ * κ⁻¹, ?_, by rw [← e, mul_smul, inv_smul_smul, e']⟩
  have inv : C.act κ⁻¹ = 1 := by
    have he := map_mul C.act κ κ⁻¹
    rw [mul_inv_cancel, map_one, hk, one_mul] at he
    exact he.symm
  rw [map_mul, ht, inv, one_mul]

theorem comp {R : PlaceSystem Γ V'' X''} {c : V' → V''} {t : X' → X''}
    (h' : Q.IsLift R C c t) (h : P.IsLift Q C b s) : P.IsLift R C (c ∘ b) (t ∘ s) :=
  ⟨fun v => by rw [Function.comp_apply, h.dot, h'.dot, Function.comp_apply],
    h'.respects.comp h.respects⟩

/-- The transition on cocharacter quotients attached to a lift. -/
def transition (h : P.IsLift Q C b s) : C.plus P.chosen →ₗ[ℤ] C.plus Q.chosen :=
  shriek h.respects h.mapsTo

theorem transition_eq (h : P.IsLift Q C b s) (h' : P.IsLift Q C b s') :
    h.transition = h'.transition := by
  refine shriek_eq h.respects h.mapsTo h'.respects h'.mapsTo ?_ (h.sameFiber h')
  rintro _ ⟨v, rfl⟩
  rw [h.dot, h'.dot]

theorem transition_comp {R : PlaceSystem Γ V'' X''} {c : V' → V''} {t : X' → X''}
    (h' : Q.IsLift R C c t) (h : P.IsLift Q C b s) :
    h'.transition.comp h.transition = (h'.comp h).transition :=
  shriek_comp h'.respects h'.mapsTo h.respects h.mapsTo

theorem localize_transition (h : P.IsLift Q C b s) (hb : Function.Injective b) (v : V)
    (r : Transporters Γ (P.dot v)) (r' : Transporters Γ (s (P.dot v))) :
    (C.localize Q.chosen r').comp h.transition =
      (localTransition h.respects (P.dot v)).comp (C.localize P.chosen r) :=
  localize_shriek h.respects h.mapsTo (P.separated v) (h.reflect hb v) r r'

end IsLift

end PlaceSystem

end Langlands.Endoscopy.Rigid.Global
