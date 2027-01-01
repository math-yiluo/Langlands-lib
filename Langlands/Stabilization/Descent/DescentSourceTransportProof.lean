import Langlands.Stabilization.Descent.DescentSourceTransport
import Langlands.Stabilization.Descent.ExceptionalParametersProof

/-! # Marking at an arbitrary origin and on a stable class -/

set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open StableParameters PrenormParameters DescentStrict

variable {F : Type} [Field F] {C : Coordinates F} {p q : Pair C}

private theorem translate_origin (e : C.E) (z : C.Z) (y : C.T) :
    C.present (z.val * (y / C.theta y)) e = C.present 1 (z • e) := by
  symm
  exact (C.fibres _ _ _ _).mpr ⟨z, y, by rw [one_mul], by simp⟩

/-- A marking supplies a presentation with trivial torus factor. -/
theorem DescentStrict.Marked.exists_origin (hm : Marked p) :
    ∃ e : C.E, p.mu = C.present 1 e := by
  obtain ⟨e, z, y, h⟩ := hm
  exact ⟨z • e, h.trans (translate_origin e z y)⟩

private theorem marked_iff_factor {t : C.T} {e : C.E} (ht : p.mu = C.present t e) :
    Marked p ↔ ∃ (z : C.Z) (y : C.T), t = z.val * (y / C.theta y) := by
  constructor
  · intro hm
    obtain ⟨e', he'⟩ := hm.exists_origin
    obtain ⟨z, y, hy, _⟩ := (C.fibres 1 e' t e).mp (he'.symm.trans ht)
    exact ⟨z, y, by simpa only [one_mul] using hy⟩
  · rintro ⟨z, y, rfl⟩
    exact ⟨e, z, y, ht⟩

private theorem transport_marking (hc : FullCentre C) (h : q.classOf = p.classOf)
    (hm : Marked p) : Marked q ∧ q.mu = p.mu ∧ FixedOrigin C p.mu := by
  obtain ⟨e, he⟩ := hm.exists_origin
  have hw : ∀ w, C.act w p.mu = p.mu := by
    rw [he]
    exact hc.2.1 e
  have hmu := q.mu_of_class_eq p hw h
  refine ⟨?_, hmu, ⟨e, he⟩, fun σ => ?_⟩
  · unfold Marked
    rw [hmu]
    exact hm
  · exact (C.act (p.omega σ)).injective ((p.fixes σ).trans (hw _).symm)

theorem descentSourceTransport : DescentSourceTransportStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ C p t e ht
    refine ⟨marked_iff_factor ht, ?_⟩
    rintro z y rfl
    exact ht.trans (translate_origin e z y)
  · intro F _ C hc p q h
    exact ⟨⟨fun hm => (transport_marking hc h.symm hm).1,
      fun hm => (transport_marking hc h hm).1⟩, fun hm => (transport_marking hc h hm).2⟩
  · intro F _ _ L G θ A D M p t ht
    have hp : p.mu = M.present t (QuotientGroup.mk (1 : centre A)) := by
      rw [M.present_mk, Subgroup.coe_one, mul_one, ht]
    exact ⟨hp, marked_iff_factor (p := p) hp⟩

end Langlands.Stabilization.Descent
