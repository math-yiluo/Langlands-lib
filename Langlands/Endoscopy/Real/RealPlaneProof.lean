import Langlands.Endoscopy.Real.RealPlaneStatement

/-! # Classification of irreducible orthogonal planes of the real Weil group -/

noncomputable section

namespace Langlands.Endoscopy.Real

open Parameter Weil.Archimedean RealWeil Module

/-- On the circle the quotient by the conjugate is the square. Every nonzero
integer power map on the circle is surjective, so the signed index is determined. -/
private theorem angular_index_eq {a b : ℤ}
    (h : ∀ z : ComplexWeil, (z / star z) ^ a = (z / star z) ^ b) : a = b := by
  by_contra hab
  let : NeZero (2 * (a - b)) := ⟨by omega⟩
  obtain ⟨t, ht'⟩ := (Circle.isQuotientCoveringMap_zpow (2 * (a - b))).surjective (-1)
  have hu : (-1 : Circle) ≠ 1 := by
    intro he
    have hval := congrArg (fun t : Circle => (t : ℂ)) he
    norm_num at hval
  have ht : star (Circle.toUnits t) = (Circle.toUnits t)⁻¹ := by
    rw [← map_inv]
    exact Units.ext (Circle.coe_inv_eq_conj t).symm
  apply hu
  rw [← ht']
  suffices he : Circle.toUnits (t ^ (2 * (a - b))) = Circle.toUnits 1 from
    Circle.ext (congrArg Units.val he)
  rw [map_one, map_zpow, zpow_mul, zpow_ofNat, sq, ← div_inv_eq_mul, ← ht,
    zpow_sub, h, mul_inv_cancel]

variable {n : ℕ} {r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ}

/-- In a basis exchanged by the lift, a trivial complex action would fix the
sum of the two basis vectors and hence contradict irreducibility. -/
private theorem plane_character_nontrivial (hn : n = 2) (hirr : (columnRep r).IsIrreducible)
    (b : Basis (Fin 2) ℂ (Fin n → ℂ))
    (hj₀ : columnRep r j (b 0) = b 1) (hj₁ : columnRep r j (b 1) = b 0)
    (h₀ : ∀ z, columnRep r (ofComplex z) (b 0) = b 0)
    (h₁ : ∀ z, columnRep r (ofComplex z) (b 1) = b 1) : False := by
  have hv : b 0 + b 1 ≠ 0 := by
    intro h
    have he := congrArg (fun x => b.repr x 0) h
    simp at he
  have hfix (w : RealWeil) : columnRep r w (b 0 + b 1) = b 0 + b 1 := by
    rcases cases_complex_j w with hw | hw
    · rw [hw, map_add, h₀, h₁]
    · rw [hw, map_mul, Module.End.mul_apply, map_add, hj₀, hj₁, map_add, h₁, h₀, add_comm]
  have hspan := FiniteIndexRestriction.span_orbit_eq_top (columnRep r) hirr hv
  simp_rw [hfix, Set.range_const] at hspan
  have hd := finrank_span_singleton (K := ℂ) hv
  rw [hspan, finrank_top] at hd
  simp [hn] at hd

/-- The linear map from the induced model to the given plane sends each
coordinate vector to the corresponding eigenvector. -/
private theorem plane_equiv_of_basis (k : ℕ) (b : Basis (Fin 2) ℂ (Fin n → ℂ))
    (h₀ : ∀ z, columnRep r (ofComplex z) (b 0) = (planeCharacter k z : ℂ) • b 0)
    (h₁ : ∀ z, columnRep r (ofComplex z) (b 1) = (planeCharacter k (star z) : ℂ) • b 1)
    (hj₀ : columnRep r j (b 0) = b 1) (hj₁ : columnRep r j (b 1) = b 0) :
    Nonempty ((columnRep r).Equiv (twoDimensionalAction (planeCharacter k))) := by
  let e := (LinearEquiv.finTwoArrow ℂ ℂ).symm.trans b.equivFun.symm
  have he (x : ℂ × ℂ) : e x = x.1 • b 0 + x.2 • b 1 := by
    rw [LinearEquiv.trans_apply, Basis.equivFun_symm_apply, Fin.sum_univ_two]
    rfl
  let σ := twoDimensionalAction (planeCharacter k)
  have hc (z : ComplexWeil) (x : ℂ × ℂ) :
      e (σ (ofComplex z) x) = columnRep r (ofComplex z) (e x) := by
    rw [he, he, map_add, map_smul, map_smul, h₀, h₁, smul_smul, smul_smul]
    simp only [σ, twoDimensionalAction_ofComplex, mul_comm]
  have hj (x : ℂ × ℂ) : e (σ j x) = columnRep r j (e x) := by
    rw [he, he, map_add, map_smul, map_smul, hj₀, hj₁]
    simp only [σ, twoDimensionalAction_j, planeCharacter_neg_one, Units.val_one, one_mul, add_comm]
  suffices h : σ.Equiv (columnRep r) from ⟨h.symm⟩
  refine Representation.Equiv.mk e (fun w => LinearMap.ext fun x => ?_)
  change e (σ w x) = columnRep r w (e x)
  rcases cases_complex_j w with hw | hw
  · rw [hw, hc]
  · rw [hw, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc, hj]

/-- A nonzero coordinate of the image of an eigenvector determines the
model index as the absolute value of its signed half-weight. -/
private theorem index_of_plane_equiv {a : ℤ} {k : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (he : ∀ z : ComplexWeil, columnRep r (ofComplex z) v =
      (((z / star z) ^ a : ℂˣ) : ℂ) • v)
    (e : (columnRep r).Equiv (twoDimensionalAction (planeCharacter k))) : k = a.natAbs := by
  have hx : e v ≠ 0 := fun h => hv (e.injective (h.trans (map_zero e).symm))
  have h (z : ComplexWeil) : (((z / star z) ^ a : ℂˣ) : ℂ) • e v =
      ((planeCharacter k z : ℂ) * (e v).1, (planeCharacter k (star z) : ℂ) * (e v).2) := by
    have h' : e (columnRep r (ofComplex z) v) =
        twoDimensionalAction (planeCharacter k) (ofComplex z) (e v) :=
      e.toIntertwiningMap.isIntertwining _ _ (ofComplex z) v
    rw [he, map_smul, twoDimensionalAction_ofComplex] at h'
    exact h'
  by_cases hf : (e v).1 = 0
  · have hs : (e v).2 ≠ 0 := fun hzero => hx (Prod.ext hf hzero)
    have ha : a = -(k : ℤ) := by
      apply angular_index_eq
      intro z
      rw [zpow_neg, zpow_natCast]
      change _ = (planeCharacter k z)⁻¹
      rw [← planeCharacter_star]
      exact Units.ext (mul_right_cancel₀ hs (congrArg Prod.snd (h z)))
    simp [ha]
  · have ha : a = (k : ℤ) := by
      apply angular_index_eq
      intro z
      rw [zpow_natCast]
      exact Units.ext (mul_right_cancel₀ hf (congrArg Prod.fst (h z)))
    simp [ha]

/-- The induction index is the absolute value of the signed half-weight. -/
theorem realPlane : RealPlaneStatement := by
  intro n r hn hirr hp hc
  obtain ⟨b, η, hneg, hs, h₀, h₁, hj₀, hj₁⟩ := plane_eigencharacters hirr hp hn hc
  obtain ⟨a, ha⟩ := even_angular_weight η hneg hs
  have hne : a ≠ 0 := by
    intro hz
    apply plane_character_nontrivial hn hirr b hj₀ hj₁
    · intro z
      rw [h₀, ha, hz, zpow_zero, Units.val_one, one_smul]
    · intro z
      rw [h₁, ha, hz, zpow_zero, Units.val_one, one_smul]
  refine ⟨a.natAbs, ⟨Int.natAbs_pos.mpr hne, ?_⟩, ?_⟩
  · rcases Int.natAbs_eq a with hpos | hneg'
    · have hη (z : ComplexWeil) : η z = planeCharacter a.natAbs z := by
        rw [ha]
        conv_lhs => rw [hpos, zpow_natCast]
        rfl
      exact plane_equiv_of_basis _ b (by simpa only [hη] using h₀)
        (by simpa only [hη] using h₁) hj₀ hj₁
    · have hη (z : ComplexWeil) : η z = planeCharacter a.natAbs (star z) := by
        rw [ha, planeCharacter_star]
        conv_lhs => rw [hneg', zpow_neg, zpow_natCast]
        rfl
      apply plane_equiv_of_basis _ (b.reindex (Equiv.swap 0 1)) <;>
        simp only [Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
          Equiv.swap_apply_right, h₀, h₁, hη, star_star, hj₀, hj₁, forall_const]
  · rintro k ⟨_, ⟨e⟩⟩
    apply index_of_plane_equiv (b.ne_zero 0) _ e
    intro z
    rw [h₀, ha]

end Langlands.Endoscopy.Real
