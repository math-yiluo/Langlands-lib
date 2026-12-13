import Langlands.BaseChange.Unitary.SimilitudeCyclicUnitDescent

/-! # Relative coordinates in a cyclic norm resolution -/

noncomputable section

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {A B C D : Type} [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
  {i : A →* B} {j : C →* D} {s : B →* B} {t : D →* D} {l : ℕ}
  {r : A →* C} {q : B →* D}

/-- The parameter `a` remaining after normalizing a lift `x` and its Gram
`d` relative to `x₀` and `d₀`. -/
def IsCyclicResolutionCoordinate (j : C →* D) (s : B →* B) (q : B →* D)
    (x₀ : B) (d₀ : D) (x : B) (d : D) (a : C) : Prop :=
  ∃ w : B, w / s w = x / x₀ ∧ q w * j a = d / d₀

/-- Relative equivalence uses the same change of basis for both components. -/
def CyclicResolutionEquivalent (s : B →* B) (q : B →* D) (x : B) (d : D) (y : B) (e : D) : Prop :=
  ∃ z : B, z / s z = x / y ∧ q z = d / e

variable {x₀ x y : B} {d₀ d e : D} {a b : C}

/-- A norm lift of an element in the kernel of the resolution has a compatible
Gram parameter by Hilbert 90 in the target group. -/
theorem exists_cyclicResolution_base (ht : CyclicUnitDescent j t l)
    (hiq : ∀ a, q (i a) = j (r a)) (hst : ∀ z, q (s z) = t (q z))
    {g : A} (hg : r g = 1) (hx : cyclicOrbitProduct s l x₀ = i g) :
    ∃ d₀, q x₀ = d₀ / t d₀ := by
  have h : cyclicOrbitProduct t l (q x₀) = 1 := by
    rw [← cyclicOrbitProduct_map q hst, hx, hiq, hg, map_one]
  exact (ht.hilbert _ h).imp fun _ h' => h'.symm

theorem exists_cyclicResolution_coordinate (hs : CyclicUnitDescent i s l)
    (ht : CyclicUnitDescent j t l) (hst : ∀ z, q (s z) = t (q z))
    (hn : cyclicOrbitProduct s l x = cyclicOrbitProduct s l x₀)
    (h₀ : q x₀ = d₀ / t d₀) (h : q x = d / t d) :
    ∃ a : C, IsCyclicResolutionCoordinate j s q x₀ d₀ x d a := by
  obtain ⟨w, hw⟩ := hs.compare hn
  have he := congrArg q hw
  rw [map_div, map_div, hst, h, h₀, div_div_div_comm d, ← map_div] at he
  have hf : t (d / d₀ / q w) = d / d₀ / q w := by
    rw [map_div]
    exact (div_eq_div_iff_mul_eq_mul.mpr ((mul_comm _ _).trans
      (div_eq_div_iff_mul_eq_mul.mp he)))
  obtain ⟨a, ha⟩ := ht.descend _ hf
  exact ⟨a, w, hw, by rw [ha, mul_div_cancel]⟩

namespace IsCyclicResolutionCoordinate

theorem relative (ha : IsCyclicResolutionCoordinate j s q x₀ d₀ x d a)
    (hb : IsCyclicResolutionCoordinate j s q x₀ d₀ y e b) :
    ∃ w : B, w / s w = x / y ∧ q w * j (a / b) = d / e := by
  obtain ⟨u, hu, hd⟩ := ha
  obtain ⟨v, hv, he⟩ := hb
  refine ⟨u / v, ?_, ?_⟩
  · rw [map_div, div_div_div_comm, hu, hv, div_div_div_cancel_right]
  · rw [map_div, map_div, ← mul_div_mul_comm, hd, he, div_div_div_cancel_right]

theorem equivalent_iff (hs : CyclicUnitDescent i s l)
    (hiq : ∀ a, q (i a) = j (r a)) (hj : Function.Injective j)
    (ha : IsCyclicResolutionCoordinate j s q x₀ d₀ x d a)
    (hb : IsCyclicResolutionCoordinate j s q x₀ d₀ y e b) :
    CyclicResolutionEquivalent s q x d y e ↔
      (QuotientGroup.mk a : C ⧸ r.range) = QuotientGroup.mk b := by
  obtain ⟨w, hw, hq⟩ := ha.relative hb
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨z, hz, he⟩
    have hf : s (z / w) = z / w := by
      symm
      apply div_eq_one.mp
      rw [map_div, div_div_div_comm, hz, hw, div_self']
    obtain ⟨c, hc⟩ := hs.descend _ hf
    refine ⟨c, hj ?_⟩
    rw [← hiq, hc, map_div, he, ← hq, mul_div_cancel_left]
  · rintro ⟨c, hc⟩
    refine ⟨w * i c, ?_, ?_⟩
    · rw [map_mul, hs.fixed, mul_div_mul_right_eq_div, hw]
    · rw [map_mul, hiq, hc, hq]

/-- Coordinates commute with any compatible change of coefficients. -/
theorem map {B' C' D' : Type} [CommGroup B'] [CommGroup C'] [CommGroup D']
    {j' : C' →* D'} {s' : B' →* B'} {q' : B' →* D'}
    (f : B →* B') (u : C →* C') (v : D →* D') (hj : ∀ z, v (j z) = j' (u z))
    (hs : ∀ z, f (s z) = s' (f z)) (hq : ∀ z, q' (f z) = v (q z))
    (h : IsCyclicResolutionCoordinate j s q x₀ d₀ x d a) :
    IsCyclicResolutionCoordinate j' s' q' (f x₀) (v d₀) (f x) (v d) (u a) := by
  obtain ⟨w, hw, hd⟩ := h
  exact ⟨f w, by rw [← hs, ← map_div, hw, map_div], by rw [hq, ← hj, ← map_mul, hd, map_div]⟩

end IsCyclicResolutionCoordinate

end Langlands.BaseChange.Unitary
