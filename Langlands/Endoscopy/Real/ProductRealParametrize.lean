import Langlands.Endoscopy.Real.ProductRealParity

/-! # Parametrizing the oriented spectrum without repetitions -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Parameter Weil.Archimedean CM TorusCocycle

universe u
variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {x : RealSum} {k : s.I → ℕ} {D : RealData.{u} s} {C : Chamber s k}

/-- The signed permutations of the same parity as a reference move. -/
abbrev ParityMoves (u : Move s) := {v : Move s // flips u = flips v}

/-- Change the sign at one source coordinate before moving the pairs. -/
def toggle (i : Index s) (v : Move s) : Move s :=
  (v.1,fun j => if j = i then !(v.2 j) else v.2 j)

theorem toggle_twice (i : Index s) (v : Move s) : toggle i (toggle i v) = v := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j = i <;> simp [toggle, hj]

theorem flips_toggle (i : Index s) (v : Move s) : flips (toggle i v) = -flips v := by
  let f (w : Move s) (j : Index s) : ℂ := if w.2 j then -1 else 1
  have he : ∏ j ∈ Finset.univ.erase i, f (toggle i v) j = ∏ j ∈ Finset.univ.erase i, f v j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [f, toggle, (Finset.mem_erase.mp hj).1]
  have hi : f (toggle i v) i = -f v i := by cases h : v.2 i <;> simp [f,toggle,h]
  change ∏ j, f (toggle i v) j = -∏ j, f v j
  rw [← Finset.prod_erase_mul _ (f (toggle i v)) (Finset.mem_univ i), he, hi, mul_neg,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem flips_sign (v : Move s) : flips v = 1 ∨ flips v = -1 := by
  apply mul_self_eq_one_iff.mp
  rw [flips, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

theorem flips_toggle_iff (i : Index s) (u v : Move s) :
    flips u = flips (toggle i v) ↔ flips u ≠ flips v := by
  rw [flips_toggle]
  rcases flips_sign u with hu | hu <;> rcases flips_sign v with hv | hv <;> norm_num [hu,hv]

theorem Chamber.exponent_toggle {i : Index s} (hi : C.ordered i = 0) (v : Move s) :
    C.exponent (toggle i v) = C.exponent v := by
  funext j
  unfold Chamber.ordered at hi
  by_cases hj : v.1.symm j = i <;> simp [Chamber.exponent, toggle, hj, hi]

theorem card_parityMoves (hn : s.NO = 2 * (m + 1)) (u : Move s) :
    Fintype.card (ParityMoves u) = (m + 1).factorial * 2 ^ m := by
  let i := chamberOrder hn none
  let e : ParityMoves u ≃ {v : Move s // ¬flips u = flips v} := {
    toFun v := ⟨toggle i v.val,fun he => (flips_toggle_iff i u _).mp he v.property⟩
    invFun v := ⟨toggle i v.val,(flips_toggle_iff i u _).mpr v.property⟩
    left_inv v := Subtype.ext (toggle_twice i v.val)
    right_inv v := Subtype.ext (toggle_twice i v.val) }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype_compl (fun v => flips u = flips v)] at h
  have hc : Fintype.card (Move s) = (m + 1).factorial * 2 ^ m * 2 := by
    simp only [Move, Index, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hn, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      pow_succ, mul_assoc]
  rw [hc] at h
  unfold ParityMoves at *
  omega

namespace OrientedSpectrum

variable {u : Move s} (hu : OrientedSpectrum φ (C.exponent u))
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k)

include hu h hx in
theorem iff_move (e : Index s → ℤ) :
    OrientedSpectrum φ e ↔ ∃ v : ParityMoves u, C.exponent v.val = e := by
  constructor
  · intro he
    obtain ⟨v,rfl⟩ := (C.signedSpectrum_iff hx e).mp (he.signed h hx)
    by_cases hv : flips u = flips v
    · exact ⟨⟨v,hv⟩,rfl⟩
    · have hs := ((hu.iff_parity h hx v).mp he).resolve_left hv
      obtain ⟨i,hi⟩ := (h.stable_iff_zero hx (C.ordered_spectrum hx)).mp hs
      exact ⟨⟨toggle i v,(flips_toggle_iff i u v).mpr hv⟩,Chamber.exponent_toggle hi v⟩
  · rintro ⟨v,rfl⟩
    exact (hu.iff_parity h hx _).mpr (.inl v.property)

/-- One parity parametrizes the whole oriented spectrum, including when zero is a weight. -/
def moveEquiv (hu : OrientedSpectrum φ (C.exponent u)) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) : ParityMoves u ≃ {e : Index s → ℤ // OrientedSpectrum φ e} :=
  Equiv.ofBijective (fun v => ⟨C.exponent v.val,(hu.iff_parity h hx v.val).mpr (.inl v.property)⟩) (by
    constructor
    · intro v w he
      have he' : C.exponent v.val = C.exponent w.val := congrArg Subtype.val he
      apply Subtype.ext
      apply C.orbit_injective (.inr (v.property.symm.trans w.property))
      apply MonoidHom.ext
      intro t
      simp only [Chamber.monomial, MonoidHom.coe_mk, OneHom.coe_mk, he']
    · intro e
      obtain ⟨v,hv⟩ := (hu.iff_move h hx e.val).mp e.property
      exact ⟨v,Subtype.ext hv⟩)

include h hx in
theorem card : Nat.card {e : Index s → ℤ // OrientedSpectrum φ e} = (m + 1).factorial * 2 ^ m := by
  obtain ⟨e,he⟩ := exists_exponent h hx
  obtain ⟨v,rfl⟩ := (hx.chamber.signedSpectrum_iff hx e).mp (he.signed h hx)
  rw [← Nat.card_congr (he.moveEquiv h hx), Nat.card_eq_fintype_card, card_parityMoves (h.degree hx)]

end OrientedSpectrum
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
