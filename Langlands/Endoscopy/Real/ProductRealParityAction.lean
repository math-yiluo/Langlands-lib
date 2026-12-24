import Langlands.Endoscopy.Real.ProductRealAlternant

/-! # Signed coordinate changes in the type D character formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

universe u v w r
variable {s : Shape} {k : s.I → ℕ} {a b : Move s}

/-- Substitute `act p t` for `t` in the monomial indexed by a move. -/
def moveSubstitution (p : Move s) : Equiv.Perm (Move s) where
  toFun v := (p.1 * v.1, fun i => xor (v.2 i) (p.2 (v.1 i)))
  invFun v := (p.1⁻¹ * v.1, fun i => xor (v.2 i) (p.2 (p.1⁻¹ (v.1 i))))
  left_inv v := by
    apply Prod.ext
    · exact inv_mul_cancel_left _ _
    · funext i
      simp only [Equiv.Perm.mul_apply, show p.1⁻¹ (p.1 (v.1 i)) = v.1 i from p.1.symm_apply_apply _]
      cases v.2 i <;> cases p.2 (v.1 i) <;> rfl
  right_inv v := by
    apply Prod.ext
    · exact mul_inv_cancel_left _ _
    · funext i
      simp only [Equiv.Perm.mul_apply]
      cases v.2 i <;> cases p.2 (p.1⁻¹ (v.1 i)) <;> rfl

theorem act_moveSubstitution (p v : Move s) (t : Coordinates s) :
    act (moveSubstitution p v) t = act v (act p t) := by
  funext i
  change (if xor (v.2 i) (p.2 (v.1 i)) then (t (p.1 (v.1 i)))⁻¹ else t (p.1 (v.1 i))) = _
  cases hv : v.2 i <;> cases hp : p.2 (v.1 i) <;> simp [act,hv,hp]

theorem flips_moveSubstitution (p v : Move s) :
    flips (moveSubstitution p v) = flips p * flips v := by
  have he : flips p = ∏ i, if p.2 (v.1 i) then (-1 : ℂ) else 1 :=
    (Equiv.prod_comp v.1 (fun j => if p.2 j then (-1 : ℂ) else 1)).symm
  rw [he,flips,flips,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (if xor (v.2 i) (p.2 (v.1 i)) then (-1 : ℂ) else 1) = _
  cases v.2 i <;> cases p.2 (v.1 i) <;> norm_num

/-- Substitution moves the summation coset and contributes the permutation signature. -/
theorem Chamber.parityAlternant_act (C : Chamber s k) (p : Move s)
    (hb : flips b = flips p * flips a) (t : Coordinates s) :
    C.parityAlternant a (act p t) = ((p.1.sign : ℤ) : ℂ) * C.parityAlternant b t := by
  have hp : flips p ≠ 0 := by rcases flips_sign p with h|h <;> simp [h]
  let e : ParityMoves a ≃ ParityMoves b := (moveSubstitution p).subtypeEquiv fun v => by
    change flips a = flips v ↔ flips b = flips (moveSubstitution p v)
    rw [hb,flips_moveSubstitution,mul_right_inj' hp]
  rw [parityAlternant,parityAlternant,Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro v
  change _ = ((p.1.sign : ℤ) : ℂ) * ((((p.1 * v.val.1).sign : ℤ) : ℂ) *
    ∏ j, (act (moveSubstitution p v.val) t j : ℂ) ^ C.weight j)
  rw [act_moveSubstitution,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rcases Int.units_eq_one_or p.1.sign with h|h <;> simp [h]

/-- A coordinate permutation and inversions transport the quotient between the
corresponding parity cosets, without any regularity assumption on the coordinates. -/
theorem Chamber.quotient_act (C : Chamber s k) (hn : s.NO % 2 = 0) (p : Move s)
    (hb : flips b = flips p * flips a) (q : ℂ) (t : Coordinates s) :
    q * C.parityAlternant a (act p t) / denominator (act p t) =
      q * C.parityAlternant b t / denominator t := by
  rw [C.parityAlternant_act p hb,denominator_act,orientation,hn,pow_zero,one_mul,mul_left_comm]
  exact mul_div_mul_left _ _ (by exact_mod_cast p.1.sign.ne_zero)

namespace Frame
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s}
  {D : RealData.{r} s} {x : RealSum} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  [PreconnectedSpace (R.cartanSubgroup 𝔥)]

include hc ht hP hind h hx in
/-- The oriented class sum agrees at regular points related by even signed
coordinate changes. All signed changes are allowed for a stable section. -/
theorem classSum_eq_of_act (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (t t' : R.cartanSubgroup 𝔥) (hr : R.IsRegular (t.val : G)) (hr' : R.IsRegular (t'.val : G))
    (p : Move s) (hp : flips p = 1 ∨ φ.Stable) (he : F.values t' = act p (F.values t)) :
    (∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t'.val) =
      ∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val := by
  obtain ⟨e,he'⟩ := OrientedSpectrum.exists_exponent h hx
  obtain ⟨a,rfl⟩ := (hx.chamber.signedSpectrum_iff hx e).mp (he'.signed h hx)
  have hb : OrientedSpectrum φ (hx.chamber.exponent (moveSubstitution p a)) := by
    apply (he'.iff_parity h hx _).mpr
    exact hp.imp_left fun h1 => by rw [flips_moveSubstitution,h1,one_mul]
  have hn : s.NO % 2 = 0 := by have := h.degree hx; omega
  rw [classSum_eq_alternant hc ht hP hind h hx he' μ t' hr',
    classSum_eq_alternant hc ht hP hind h hx hb μ t hr,he,
    hx.chamber.quotient_act hn p (flips_moveSubstitution p a)]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
