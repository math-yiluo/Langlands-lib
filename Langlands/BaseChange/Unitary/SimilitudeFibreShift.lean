import Langlands.BaseChange.Unitary.SimilitudeNormCentralizer

/-! # Shifting all rational orbits in a stable norm fibre -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

variable {S X Z : Type} [Group S] [Group X] [Group Z]

/-- The same geometric conjugator relates the ordered norm to the base point
and the two centralizer parameters to each other. -/
def SimilitudeShift (θ : X →* X) (d : ℕ) (J : S →* Z) (L : X →* Z)
    (g a : S) (u b : X) : Prop :=
  b ∈ twistedCentralizer θ u ∧ ∃ c : Z,
    c⁻¹ * J g * c = L (similitudeOrderedNorm θ d u) ∧ c⁻¹ * J a * c = L b

namespace SimilitudeShift

variable {θ : X →* X} {d : ℕ} {J : S →* Z} {L : X →* Z} {g a : S} {u b v w : X}

/-- The inverse parameter gives a comparison over the shifted base point. -/
theorem reverse (h : SimilitudeShift θ d J L g a u b) :
    SimilitudeShift θ d J L (a ^ d * g) a⁻¹ (b * u) b⁻¹ := by
  obtain ⟨hb, c, hc, ha⟩ := h
  refine ⟨?_, c, ?_, ?_⟩
  · have hh : b⁻¹ * u * θ b = u := hb
    have he : u * θ b = b * u := by
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using congrArg (b * ·) hh
    apply Subgroup.inv_mem
    rw [mem_twistedCentralizer, inv_mul_cancel_left, he]
  · have hp : (c⁻¹ * J a * c) ^ d = c⁻¹ * J a ^ d * c := by
      simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj c⁻¹) (J a) d).symm
    rw [similitudeOrderedNorm_mul_of_mem_twistedCentralizer _ _ hb, map_mul, map_mul,
      map_pow, map_pow, ← hc, ← ha, hp]
    group
  · rw [map_inv, map_inv, ← ha]; group

/-- On a fibre with commutative geometric centralizer, a twisted transporter
carries the matched centralizer parameters to one another. -/
theorem parameter_conj (h : SimilitudeShift θ d J L g a u b)
    (h' : SimilitudeShift θ d J L g a v w) (hL : Function.Injective L)
    (hp : ∀ z, (θ^[d]) z = z) (ha : Commute a g)
    (hcomm : ∀ x y, Commute x (J g) → Commute y (J g) → Commute x y)
    {z : X} (hz : twistedConj θ z u = v) : z⁻¹ * b * z = w := by
  obtain ⟨_, c, hc, hb⟩ := h
  obtain ⟨_, t, ht, hw⟩ := h'
  have he : (c * L z)⁻¹ * J g * (c * L z) = L (similitudeOrderedNorm θ d v) := by
    rw [← hz, similitudeOrderedNorm_twistedConj_iterate, hp, map_mul, map_mul, map_inv, ← hc]
    group
  have hh := conj_eq_on_commutativeCentralizer he ht (ha.map J) hcomm
  apply hL
  rw [map_mul, map_mul, map_inv, ← hb, ← hw, ← hh]
  group

/-- A transporter acts on the shifted points by the same twisted conjugation. -/
theorem twistedConj_mul (h : SimilitudeShift θ d J L g a u b)
    (h' : SimilitudeShift θ d J L g a v w) (hL : Function.Injective L)
    (hp : ∀ z, (θ^[d]) z = z) (ha : Commute a g)
    (hcomm : ∀ x y, Commute x (J g) → Commute y (J g) → Commute x y)
    {z : X} (hz : twistedConj θ z u = v) : twistedConj θ z (b * u) = w * v := by
  rw [← h.parameter_conj h' hL hp ha hcomm hz, ← hz, twistedConj_apply, twistedConj_apply]
  group

/-- Reversing the shift recovers every transporter of the original points. -/
theorem twistedConj_cancel (h : SimilitudeShift θ d J L g a u b)
    (h' : SimilitudeShift θ d J L g a v w) (hL : Function.Injective L)
    (hp : ∀ z, (θ^[d]) z = z) (ha : Commute a g)
    (hcomm : ∀ x y, Commute x (J (a ^ d * g)) → Commute y (J (a ^ d * g)) → Commute x y)
    {z : X} (hz : twistedConj θ z (b * u) = w * v) : twistedConj θ z u = v := by
  have hai : Commute a⁻¹ (a ^ d * g) := (((Commute.refl a).pow_right d).mul_right ha).inv_left
  simpa only [inv_mul_cancel_left] using h.reverse.twistedConj_mul h'.reverse hL hp hai hcomm hz

/-- Rational twisted stabilizers remain equal as subgroups. -/
theorem centralizer_eq (h : SimilitudeShift θ d J L g a u b) (hL : Function.Injective L)
    (hp : ∀ z, (θ^[d]) z = z) (ha : Commute a g)
    (hcomm : ∀ x y, Commute x (J g) → Commute y (J g) → Commute x y)
    (hcomm' : ∀ x y, Commute x (J (a ^ d * g)) → Commute y (J (a ^ d * g)) → Commute x y) :
    twistedCentralizer θ (b * u) = twistedCentralizer θ u := by
  ext z
  exact ⟨h.twistedConj_cancel h hL hp ha hcomm', h.twistedConj_mul h hL hp ha hcomm⟩

/-- Moving a complete list of rational classes gives a complete list in the
new fibre whenever the inverse comparison is available at every new point. -/
theorem representatives {p q : X → Prop} (r : SimilitudeFibreRepresentatives θ p)
    (b : Fin r.count → X) (hb : ∀ i, SimilitudeShift θ d J L g a (r.point i) (b i))
    (hL : Function.Injective L) (hp : ∀ z, (θ^[d]) z = z) (ha : Commute a g)
    (hcomm : ∀ x y, Commute x (J g) → Commute y (J g) → Commute x y)
    (hcomm' : ∀ x y, Commute x (J (a ^ d * g)) → Commute y (J (a ^ d * g)) → Commute x y)
    (hforward : ∀ i, q (b i * r.point i))
    (hback : ∀ y, q y → ∃ w, p (w * y) ∧ SimilitudeShift θ d J L (a ^ d * g) a⁻¹ y w) :
    ∃ r' : SimilitudeFibreRepresentatives θ q, r'.count = r.count ∧
      ∀ i, ∃ j, r'.point i = b j * r.point j := by
  have hd (i j : Fin r.count) (h : IsTwistedConjugate ⊤ θ (b i * r.point i) (b j * r.point j)) :
      i = j := by
    obtain ⟨z, hz, he⟩ := h
    exact r.distinct i j ⟨z, hz, (hb i).twistedConj_cancel (hb j) hL hp ha hcomm' he⟩
  have hc (y : X) (hy : q y) : ∃ i, IsTwistedConjugate ⊤ θ (b i * r.point i) y := by
    obtain ⟨w, hw, hs⟩ := hback y hy
    obtain ⟨i, z, hz, he⟩ := r.covers _ hw
    have hs' : SimilitudeShift θ d J L g a (w * y) w⁻¹ := by
      simpa only [inv_pow, inv_mul_cancel_left, inv_inv] using hs.reverse
    refine ⟨i, z, hz, ?_⟩
    exact ((hb i).twistedConj_mul hs' hL hp ha hcomm he).trans (inv_mul_cancel_left _ _)
  exact ⟨⟨r.count, fun i => b i * r.point i, hforward, hd, hc⟩, rfl, fun i => ⟨i, rfl⟩⟩

end SimilitudeShift

end Langlands.BaseChange.Unitary
