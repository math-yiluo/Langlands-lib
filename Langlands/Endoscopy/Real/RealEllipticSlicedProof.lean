import Langlands.Endoscopy.Real.RealEllipticSlicedStatement

/-! # Symplectic conjugacy of diagonal elements in the elliptic slice -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticSum EllipticConnected

namespace EllipticSliced

variable {m : ℕ} {r : PairSigns m} {a b : Points m}

/-- A nonzero entry in a first-axis column detects both the sign and the multiplier. -/
private theorem match_plane (h : Conjugate r a b) (i : Fin m) :
    ∃ j c, r (some j) = r (some i) ∧ a (some i) = SignedOrder.oriented (b (some j)) c := by
  obtain ⟨g, _, hblock, hint⟩ := h
  let e : Vectors m := Pi.single (.inl i) 1
  have he : e ≠ 0 := by
    intro heq
    have := congrFun heq (.inl i)
    simp [e] at this
  obtain ⟨k, hk⟩ : ∃ k, g e k ≠ 0 := by
    by_contra! hall
    exact he (g.injective ((funext hall).trans (map_zero g).symm))
  have hs : block r k = block r (.inl i) := by
    by_contra hne
    exact hk (hblock k (.inl i) hne)
  have hdiag : (fun j => (weight a j).val * e j) = (a (some i)).val • e := by
    funext j
    by_cases hj : j = Sum.inl i
    · subst j; rfl
    · simp [e, hj]
  have hval := hint e k
  rw [hdiag, map_smul, Pi.smul_apply, smul_eq_mul] at hval
  have hw : a (some i) = weight b k := Units.ext (mul_right_cancel₀ hk hval)
  rcases k with j | j
  · exact ⟨j, false, hs, hw⟩
  · exact ⟨j, true, hs, hw⟩

private theorem signed_match (ha : Function.Injective (eigenvalues a)) (h : Conjugate r a b) :
    ∃ v : Stabilizer r, v.val.Matches a b := by
  choose p c hs hm using match_plane h
  -- Orient the source axis so that its eigenvalue is the first target multiplier.
  have haxis (i : Fin m) : eigenvalues a (SignedOrder.axis i (c i)) = (b (some (p i))).val := by
    rw [SignedOrder.axis_value, hm i]
    cases c i <;> simp [SignedOrder.oriented]
  have inj : Function.Injective p := by
    intro i j hij
    have h : SignedOrder.axis i (c i) = SignedOrder.axis j (c j) :=
      ha (by rw [haxis, haxis, hij])
    have he := congrArg (Sum.elim id id) h
    simpa [SignedOrder.axis, apply_ite] using he
  let w : SignedOrder m := (Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), c)
  have hw : w.pullSigns r = r := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hs i
  exact ⟨⟨w, hw⟩, hm⟩

/-- Lift each reversal by the determinant-one change of coordinates `(x,y) ↦ (-y,x)`. -/
private def liftOrder (w : SignedOrder m) : Vectors m ≃ₗ[ℂ] Vectors m where
  toFun x := Sum.elim
    (fun j => let i := w.1.symm j; if w.2 i then -x (.inr i) else x (.inl i))
    (fun j => let i := w.1.symm j; if w.2 i then x (.inl i) else x (.inr i))
  invFun y := Sum.elim
    (fun i => if w.2 i then y (.inr (w.1 i)) else y (.inl (w.1 i)))
    (fun i => if w.2 i then -y (.inl (w.1 i)) else y (.inr (w.1 i)))
  left_inv x := by
    funext k
    rcases k with i | i <;> cases h : w.2 i <;> simp [h]
  right_inv y := by
    funext k
    rcases k with j | j <;> cases h : w.2 (w.1.symm j) <;> simp [h]
  map_add' x y := by
    funext k
    rcases k with j | j <;> cases h : w.2 (w.1.symm j) <;> simp [h, add_comm]
  map_smul' z x := by
    funext k
    rcases k with j | j <;> cases h : w.2 (w.1.symm j) <;> simp [h]

private theorem conjugate_of_match (w : SignedOrder m) (hs : w.pullSigns r = r)
    (hm : w.Matches a b) : Conjugate r a b := by
  refine ⟨liftOrder w, ?_, ?_, ?_⟩
  · intro x y
    unfold alternating
    rw [← Equiv.sum_comp w.1]
    apply Finset.sum_congr rfl
    intro i _
    cases h : w.2 i <;> simp [liftOrder, h]
    ring
  · intro k j hne
    rcases k with l | l <;> obtain ⟨i, rfl⟩ := w.1.surjective l
    all_goals
      have hr : r (some (w.1 i)) = r (some i) := congrFun hs (some i)
      change r (some (w.1 i)) ≠ block r j at hne
      rw [hr] at hne
      have hl : Sum.inl i ≠ j := fun h => hne (congrArg (block r) h)
      have hr' : Sum.inr i ≠ j := fun h => hne (congrArg (block r) h)
      simp [liftOrder, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hr']
  · intro x k
    rcases k with l | l <;> obtain ⟨i, rfl⟩ := w.1.surjective l <;>
      cases h : w.2 i <;> simp [liftOrder, weight, hm i, SignedOrder.oriented, h]

end EllipticSliced

open EllipticSliced

/-- On simple twisted spectrum, symplectic conjugacy is signed matching within sign blocks. -/
theorem realEllipticSliced : RealEllipticSlicedStatement := by
  intro m r a b ha
  refine ⟨signed_match ha, ?_⟩
  rintro ⟨⟨w, hs⟩, hm⟩
  exact conjugate_of_match w hs hm

end Langlands.Endoscopy.Real
