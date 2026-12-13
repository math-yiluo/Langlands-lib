import Langlands.BaseChange.Unitary.SimilitudeCyclicResolution

/-! # A relative cyclic coordinate and its Galois boundary -/

noncomputable section

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {A₀ C₀ A B C D Γ : Type} [CommGroup A₀] [CommGroup C₀]
  [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
  {i : A →* B} {j : C →* D} {s : B →* B} {l : ℕ}
  {r : A₀ →* C₀} {q : B →* D} {α : A₀ →* A} {β : C₀ →* C}
  {S : Γ → A →* A} {T : Γ → B →* B}

/-- The boundary of a lift `b` of `u` is the relative cocycle of a change of
basis precisely when `u` represents the residual Gram coordinate `a`. -/
theorem cyclicBoundary_iff (hs : CyclicUnitDescent i s l)
    (hinj : Function.Injective (j.comp β))
    (hr : ∀ t, q (i (α t)) = j (β (r t)))
    (hfix : ∀ ρ t, S ρ (α t) = α t)
    (hdesc : ∀ t, (∀ ρ, S ρ t = t) → ∃ t₀, α t₀ = t)
    (hcomm : ∀ ρ t, T ρ (i t) = i (S ρ t))
    {w x : B} {d : D} {a u : C₀} {b : A}
    (hw : w / s w = x) (hd : q w * j (β a) = d)
    (hfixw : ∀ ρ, T ρ w = w) (hb : q (i b) = j (β u)) :
    (∃ z, z / s z = x ∧ q z = d ∧ ∀ ρ, z / T ρ z = i (b / S ρ b)) ↔
      (QuotientGroup.mk a : C₀ ⧸ r.range) = QuotientGroup.mk u := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨z, hz, hq, hc⟩
    have hf : s (z / w) = z / w := by
      symm
      apply div_eq_one.mp
      rw [map_div, div_div_div_comm, hz, hw, div_self']
    obtain ⟨t, ht⟩ := hs.descend _ hf
    have ht' (ρ : Γ) : S ρ (t / b) = t / b := by
      symm
      apply hs.injective
      apply div_eq_one.mp
      rw [map_div, map_div, map_div, div_div_div_comm, ht, ← hcomm, ht, map_div, hfixw,
        div_div_div_cancel_right, hc, map_div, div_self']
    obtain ⟨v, hv⟩ := hdesc _ ht'
    refine ⟨v, hinj ?_⟩
    simp only [MonoidHom.comp_apply, ← hr, hv, map_div, ht, hq, hb, ← hd, mul_div_cancel_left]
  · rintro ⟨v, hv⟩
    refine ⟨w * i b * i (α v), ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hs.fixed, hs.fixed, mul_div_mul_right_eq_div,
        mul_div_mul_right_eq_div, hw]
    · rw [map_mul, map_mul, hr, hv, map_div, map_div, hb, ← hd, mul_assoc, mul_div_cancel]
    · intro ρ
      rw [map_mul, map_mul, hfixw, hcomm, hcomm, hfix, mul_div_mul_right_eq_div,
        mul_div_mul_left_eq_div, map_div]

end Langlands.BaseChange.Unitary
